module

public import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphBootstrap
public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsBochner
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local `C⁴` Minimal Graph Charts on Regular Loci of Perimeter Minimizers

This module develops the local `C⁴` minimal graphical chart machinery on the regular locus of a
perimeter minimizer in `ℝ^{m+1}`:

1. **Exact reduced boundary of global `C²` graphs**: `restrict_reducedBoundary_graphSubgraph_eq_map`
   and `mem_reducedBoundary_and_outerNormal_graphSubgraph` show that the reduced boundary of
   `graphSubgraph u` contains every point `graphImmersion u x`, carries the exact area measure
   `(graphImmersion u)_* (√(1 + ‖∇u‖²) dx)`, and has pointwise outer normal `graphUpwardNormal u x`.
2. **Local agreement of `reducedBoundary` and `outerNormal`**: two sets of locally finite perimeter
   agreeing a.e. on an open set `W` have identical reduced boundary and outer normal on `W`.
3. **`SmoothMinimalChart` calculus**: local `C⁴` minimal graph charts (produced from half-space
   tangent cones), pointwise reduced-boundary membership and `outerNormal` identification, exact
   Hausdorff measure identification `restrict_reducedBoundary_openDom`, and change of variables
   `setIntegral_openDom`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open TestFunction
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff
open scoped Pointwise

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein
open PaperLib.Geometry.MeasureTheory

section GlobalGraphBoundary

variable {m : ℕ}

/-- `graphSplitCLE m (y, u y)` coincides with `graphImmersion u y`. -/
lemma graphSplitCLE_eq_graphImmersion (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    graphSplitCLE m (y, u y) = graphImmersion u y := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · have h := congrFun (congrArg WithLp.ofLp (projInit_graphSplitCLE y (u y))) i
    simp only [projInit_apply, graphImmersion_castSucc] at h ⊢
    exact h

private lemma continuous_graphImmersion_of_continuous {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : Continuous u) : Continuous (graphImmersion u) := by
  have heq : graphImmersion u = fun y ↦ graphSplitCLE m (y, u y) :=
    funext fun y ↦ (graphSplitCLE_eq_graphImmersion u y).symm
  rw [heq]
  exact (graphSplitCLE m).continuous.comp (continuous_id.prodMk hu)

private lemma norm_le_norm_graphImmersion (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ≤ ‖graphImmersion u x‖ := by
  simpa [projInit_graphImmersion] using norm_projInit_le (graphImmersion u x)

private lemma measurableEmbedding_graphImmersion {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : Continuous u) : MeasurableEmbedding (graphImmersion u) := by
  have hcont : Continuous (graphImmersion u) := continuous_graphImmersion_of_continuous hu
  have hcomp : (projInit m) ∘ graphImmersion u = id :=
    funext fun x ↦ projInit_graphImmersion u x
  have hind : IsInducing (graphImmersion u) :=
    IsInducing.of_comp hcont (projInit m).continuous (by rw [hcomp]; exact IsInducing.id)
  have hinj : Injective (graphImmersion u) :=
    LeftInverse.injective (projInit_graphImmersion u)
  have hrange : range (graphImmersion u) =
      {z : EuclideanSpace ℝ (Fin (m + 1)) | z (Fin.last m) = u (projInit m z)} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      simp [projInit_graphImmersion]
    · intro hz
      refine ⟨projInit m z, ?_⟩
      rw [← graphSplitCLE_eq_graphImmersion, ← hz, graphSplitCLE_projInit_last]
  have hclosed_range : IsClosed (range (graphImmersion u)) := by
    rw [hrange]
    exact isClosed_eq (EuclideanSpace.proj (Fin.last m)).continuous
      (hu.comp (projInit m).continuous)
  have hemb : IsEmbedding (graphImmersion u) := IsEmbedding.mk hind hinj
  exact (IsClosedEmbedding.mk hemb hclosed_range).measurableEmbedding

private lemma isFiniteMeasureOnCompacts_graphMeasure {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    IsFiniteMeasureOnCompacts (Measure.map (graphImmersion u)
      (volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x))) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hemb := measurableEmbedding_graphImmersion hu.continuous
  rw [Measure.map_apply hemb.measurable hK.measurableSet,
    withDensity_apply _ (hemb.measurable hK.measurableSet)]
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : graphImmersion u ⁻¹' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := fun x hx ↦
    mem_closedBall_zero_iff.mpr ((norm_le_norm_graphImmersion u x).trans
      (mem_closedBall_zero_iff.mp (hKR hx)))
  have hcont : Continuous (graphAreaElement u) := (contDiff_graphAreaElement hu).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  calc ∫⁻ x in graphImmersion u ⁻¹' K, ENNReal.ofReal (graphAreaElement u x)
      ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ENNReal.ofReal (graphAreaElement u x) := lintegral_mono_set hsub
    _ ≤ ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (max M 0) :=
        setLIntegral_mono' measurableSet_closedBall fun x hx ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hM x hx).trans (le_max_left M 0)))
    _ = ENNReal.ofReal (max M 0) * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) R) := by
        rw [setLIntegral_const]
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

private lemma subtype_val_image_preimage_top {E : Type*} [TopologicalSpace E] (T : Set E) :
    (Subtype.val : (⊤ : Opens E) → E) '' ((Subtype.val : (⊤ : Opens E) → E) ⁻¹' T) = T := by
  ext z
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz ↦ ⟨⟨z, trivial⟩, hz, rfl⟩⟩

/-- Exact identification of the variation measure of a global `C²` graph subgraph on `⊤`. -/
private lemma variationMeasure_graphSubgraph_eq {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))
        ((graphSubgraph u).indicator 1) =
      (Measure.map (graphImmersion u)
        (volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x))).comap
        (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) := by
  let μ_u : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
    Measure.map (graphImmersion u)
      (volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x))
  have : IsFiniteMeasureOnCompacts μ_u := isFiniteMeasureOnCompacts_graphMeasure hu
  have hemb_top :
      MeasurableEmbedding (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) :=
    MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  have := Measure.OuterRegular.comap' μ_u continuous_subtype_val hemb_top
  have hhlfp := hasLocallyFinitePerimeterOn_graphSubgraph hu
  refine (eq_variationMeasure hhlfp.locallyIntegrableOn hhlfp.2 fun U _ ↦ ?_).symm
  rw [hemb_top.comap_apply, subtype_val_image_preimage_top]
  have hemb_gi := measurableEmbedding_graphImmersion hu.continuous
  rw [Measure.map_apply hemb_gi.measurable U.isOpen.measurableSet,
    withDensity_apply _ (hemb_gi.measurable U.isOpen.measurableSet),
    ← perimeter_def, perimeter_graphSubgraph hu U]

/-- **Exact reduced-boundary Hausdorff measure of a global `C²` graph subgraph**:
`μHE[m] ⌞ ∂*(graphSubgraph u) = (graphImmersion u)_* (√(1 + ‖∇u‖²) dx)`. -/
theorem restrict_reducedBoundary_graphSubgraph_eq_map {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) (graphSubgraph u)) =
      Measure.map (graphImmersion u)
        (volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x)) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m := by simp [finrank_euclideanSpace]
  have hmap := map_variationMeasure_eq_restrict_reducedBoundary
    (E := EuclideanSpace ℝ (Fin (m + 1))) (⊤ : Opens _) (graphSubgraph u)
  rw [hfin] at hmap
  rw [← hmap, variationMeasure_graphSubgraph_eq hu]
  have hemb_top :
      MeasurableEmbedding (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) :=
    MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  rw [hemb_top.map_comap]
  have hrange : range (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) = univ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨z, trivial⟩, rfl⟩⟩
  rw [hrange, Measure.restrict_univ]

private lemma ae_polarDensity_graphSubgraph {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) =ᵐ[
      variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)]
      fun y ↦ -graphUpwardNormal u (projInit m y.1) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hhlfp := hasLocallyFinitePerimeterOn_graphSubgraph hu
  have hcont_N : Continuous (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ↦
      -graphUpwardNormal u (projInit m y.1)) :=
    ((contDiff_graphUpwardNormal hu).continuous.comp
      ((projInit m).continuous.comp continuous_subtype_val)).neg
  have := (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))).isOpen.locallyCompactSpace
  have hloc_σ : LocallyIntegrable (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ↦
      -graphUpwardNormal u (projInit m y.1))
      (variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)) := by
    refine locallyIntegrable_iff.mpr fun K hK ↦
      Measure.integrableOn_of_bounded hK.measure_lt_top.ne hcont_N.aestronglyMeasurable (M := 1) ?_
    exact ae_of_all _ fun y ↦ by simp [norm_graphUpwardNormal_eq_one]
  refine (ae_eq_polarDensity hhlfp.locallyIntegrableOn hhlfp.2 hloc_σ fun φ ↦ ?_).symm
  have hdiv : ∫ z, divergenceCLM φ z * (graphSubgraph u).indicator 1 z =
      ∫ x, ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x := by
    have h1 : ∫ z, divergenceCLM φ z * (graphSubgraph u).indicator 1 z =
        ∫ z in graphSubgraph u,
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
            (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [← integral_indicator (measurableSet_graphSubgraph hu.continuous)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ graphSubgraph u <;> simp [hz, divergenceCLM_apply]
    rw [h1, setIntegral_graphSubgraph_trace_fderiv hu1 (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport]
  rw [hdiv]
  let ν_base : Measure (EuclideanSpace ℝ (Fin m)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x)
  let μ_u : Measure (EuclideanSpace ℝ (Fin (m + 1))) := Measure.map (graphImmersion u) ν_base
  have hvar : variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) =
      μ_u.comap (Subtype.val : (⊤ : Opens _) → _) := variationMeasure_graphSubgraph_eq hu
  rw [hvar]
  let hhomeo : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≃ₜ
      EuclideanSpace ℝ (Fin (m + 1)) := Homeomorph.Set.univ _
  have hcomap_eq : μ_u.comap (Subtype.val : (⊤ : Opens _) → _) = Measure.map hhomeo.symm μ_u := by
    ext A hA
    have hemb :
        MeasurableEmbedding (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) :=
      MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
    rw [hemb.comap_apply, Measure.map_apply hhomeo.symm.continuous.measurable hA]
    congr 1; ext z
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz ↦ ⟨⟨z, trivial⟩, hz, rfl⟩⟩
  rw [hcomap_eq, integral_map hhomeo.symm.continuous.aemeasurable
    ((φ.continuous.comp continuous_subtype_val).inner hcont_N).aestronglyMeasurable]
  have hemb_gi := measurableEmbedding_graphImmersion hu.continuous
  have hf_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ⟪φ z, -graphUpwardNormal u (projInit m z)⟫) :=
    φ.continuous.inner ((contDiff_graphUpwardNormal hu).continuous.comp (projInit m).continuous).neg
  have hstep1 : ∫ z, ⟪φ (hhomeo.symm z), -graphUpwardNormal u (projInit m (hhomeo.symm z).1)⟫
      ∂μ_u = ∫ x, ⟪φ (graphImmersion u x), -graphUpwardNormal u x⟫ ∂ν_base := by
    have hsimp :
        (fun z ↦ ⟪φ (hhomeo.symm z), -graphUpwardNormal u (projInit m (hhomeo.symm z).1)⟫)
        = fun z ↦ ⟪φ z, -graphUpwardNormal u (projInit m z)⟫ :=
      funext fun z ↦ by rfl
    rw [hsimp, integral_map hemb_gi.measurable.aemeasurable hf_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [projInit_graphImmersion]
  rw [hstep1, integral_withDensity_eq_integral_toReal_smul
    ((contDiff_graphAreaElement hu).continuous.measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (graphAreaElement_pos u x).le, smul_eq_mul, inner_neg_right]
  ring

/-- Every point `graphImmersion u x` of a global `C²` graph belongs to `reducedBoundary` and has
exact pointwise outer normal `graphUpwardNormal u x`. -/
theorem mem_reducedBoundary_and_outerNormal_graphSubgraph {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    graphImmersion u x ∈ reducedBoundary volume (⊤ : Opens _) (graphSubgraph u) ∧
    outerNormal volume (⊤ : Opens _) (graphSubgraph u) (graphImmersion u x) =
      graphUpwardNormal u x := by
  let z := graphImmersion u x
  let w₀ := -graphUpwardNormal u x
  have hhlfp := hasLocallyFinitePerimeterOn_graphSubgraph hu
  have hnorm1 : ∀ᵐ y ∂variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))
      ((graphSubgraph u).indicator 1),
      ‖polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y‖ = 1 :=
    ae_norm_polarDensity_eq_one hhlfp.locallyIntegrableOn hhlfp.2
  have htend : Tendsto (fun ρ : ℝ ↦
      ⨍ y in ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall z ρ,
        polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y
          ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1))
      (𝓝[>] 0) (𝓝 w₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
        -graphUpwardNormal u (projInit m w)) :=
      ((contDiff_graphUpwardNormal hu).continuous.comp (projInit m).continuous).neg
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) (ε / 2)
      (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    let S : Set (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :=
      ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall z ρ
    have hS_meas : MeasurableSet S :=
      isClosed_closedBall.measurableSet.preimage measurable_subtype_coe
    have hemb_top :
        MeasurableEmbedding (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) → _) :=
      MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
    have hνS_pos : 0 < variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) S := by
      rw [variationMeasure_graphSubgraph_eq hu, hemb_top.comap_apply,
        subtype_val_image_preimage_top]
      have hemb_gi := measurableEmbedding_graphImmersion hu.continuous
      rw [Measure.map_apply hemb_gi.measurable isClosed_closedBall.measurableSet,
        withDensity_apply _ (hemb_gi.measurable isClosed_closedBall.measurableSet)]
      have hopen : IsOpen (graphImmersion u ⁻¹' ball z ρ) :=
        isOpen_ball.preimage (continuous_graphImmersion_of_continuous hu.continuous)
      have hx_in : x ∈ graphImmersion u ⁻¹' ball z ρ := mem_ball_self hρ_pos
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen x hx_in
      calc (0 : ℝ≥0∞)
          < volume (ball x η) := measure_ball_pos volume x hη
        _ = ∫⁻ _ in ball x η, (1 : ℝ≥0∞) := by rw [setLIntegral_one]
        _ ≤ ∫⁻ y in ball x η, ENNReal.ofReal (graphAreaElement u y) :=
            setLIntegral_mono' measurableSet_ball fun y _ ↦ by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (one_le_graphAreaElement u y)
        _ ≤ ∫⁻ y in graphImmersion u ⁻¹' closedBall z ρ,
              ENNReal.ofReal (graphAreaElement u y) :=
            lintegral_mono_set (hη_sub.trans (preimage_mono ball_subset_closedBall))
    have hνS_lt :
        variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) S < (∞ : ℝ≥0∞) := by
      rw [variationMeasure_graphSubgraph_eq hu, hemb_top.comap_apply,
        subtype_val_image_preimage_top]
      have : IsFiniteMeasureOnCompacts (Measure.map (graphImmersion u)
          (volume.withDensity fun x ↦ ENNReal.ofReal (graphAreaElement u x))) :=
        isFiniteMeasureOnCompacts_graphMeasure hu
      exact (isCompact_closedBall z ρ).measure_lt_top
    have hae_sub : ∀ᵐ y ∂(variationMeasure volume (⊤ : Opens _)
        ((graphSubgraph u).indicator 1)).restrict S,
        ‖polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y - w₀‖ ≤ ε / 2 := by
      filter_upwards [ae_restrict_of_ae (ae_polarDensity_graphSubgraph hu),
        ae_restrict_mem hS_meas] with y hy hyS
      have hyS' : y.1 ∈ closedBall z ρ := hyS
      rw [hy]
      have hlt : dist y.1 z < δ := (mem_closedBall.mp hyS').trans_lt hρ.2
      have hdist := hδ_ball hlt
      simpa [w₀, z, projInit_graphImmersion, dist_eq_norm] using hdist.le
    have h1 : IntegrableOn (fun y : (⊤ : Opens _) ↦
        polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y) S
        (variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)) :=
      Measure.integrableOn_of_bounded hνS_lt.ne measurable_polarDensity.aestronglyMeasurable
        (M := 1) (ae_restrict_of_ae (hnorm1.mono fun _ h ↦ h.le))
    have hreal_pos :
        0 < (variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)).real S :=
      ENNReal.toReal_pos hνS_pos.ne' hνS_lt.ne
    have havg_eq : (⨍ y in S,
          polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y
            ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)) - w₀ =
        ⨍ y in S,
          (polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y - w₀)
            ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) := by
      rw [setAverage_eq, setAverage_eq, integral_sub h1 (integrableOn_const hνS_lt.ne),
        setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hreal_pos.ne', one_smul]
    have hint_n : IntegrableOn (fun y : (⊤ : Opens _) ↦
        ‖polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y - w₀‖) S
        (variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)) :=
      Measure.integrableOn_of_bounded hνS_lt.ne
        ((measurable_polarDensity.sub measurable_const).norm.aestronglyMeasurable)
        (M := ε / 2) (hae_sub.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
    rw [dist_eq_norm, havg_eq]
    calc ‖⨍ y in S,
            (polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y - w₀)
              ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1)‖
        ≤ ⨍ y in S,
            ‖polarDensity volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) y - w₀‖
              ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) :=
          norm_integral_le_integral_norm _
      _ ≤ ⨍ _ in S, (ε / 2)
            ∂variationMeasure volume (⊤ : Opens _) ((graphSubgraph u).indicator 1) := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (integral_mono_ae hint_n (integrableOn_const hνS_lt.ne) hae_sub)
            (inv_nonneg.mpr hreal_pos.le)
      _ = ε / 2 := by
          rw [setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hreal_pos.ne', one_mul]
      _ < ε := half_lt_self hε
  have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, norm_graphUpwardNormal_eq_one]
  exact ⟨mem_reducedBoundary.mpr ⟨trivial, w₀, hw₀_norm, htend⟩,
    by simpa [w₀] using outerNormal_eq_of_tendsto htend⟩

end GlobalGraphBoundary

section LocalAgreement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_polarDensity_restrict_open {W : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) :
    polarDensity volume W (s.indicator 1) =ᵐ[variationMeasure volume W (s.indicator 1)]
      fun y ↦ polarDensity volume (⊤ : Opens E) (s.indicator 1) ⟨y.1, trivial⟩ := by
  have hloc := hs.locallyIntegrableOn
  have hfin := hs.2
  have hW_loc : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) W volume :=
    hloc.mono_set (subset_univ _)
  have hW_fin : ∀ K, IsCompact K → K ⊆ (W : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (s.indicator 1) ≠ (∞ : ℝ≥0∞) :=
    fun K hK _ ↦ hfin K hK (subset_univ _)
  let incl : W → (⊤ : Opens E) := Opens.inclusion (le_top : W ≤ ⊤)
  have hemb_incl : MeasurableEmbedding incl :=
    (Opens.isOpenEmbedding_of_le (le_top : W ≤ ⊤)).measurableEmbedding
  have hcomap : variationMeasure volume W (s.indicator 1) =
      (variationMeasure volume (⊤ : Opens E) (s.indicator 1)).comap incl :=
    variationMeasure_eq_comap_inclusion hloc hfin (le_top : W ≤ ⊤)
  have hmap : (variationMeasure volume W (s.indicator 1)).map incl =
      (variationMeasure volume (⊤ : Opens E) (s.indicator 1)).restrict
        (((↑) : (⊤ : Opens E) → E) ⁻¹' (W : Set E)) :=
    map_inclusion_variationMeasure hloc hfin (le_top : W ≤ ⊤)
  have := W.isOpen.locallyCompactSpace
  have hloc_σ : LocallyIntegrable
      (fun y : W ↦ polarDensity volume (⊤ : Opens E) (s.indicator 1) (incl y))
      (variationMeasure volume W (s.indicator 1)) := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded
      hK.measure_lt_top.ne
      (measurable_polarDensity.comp hemb_incl.measurable).aestronglyMeasurable (M := 1) ?_
    have hae1 : ∀ᵐ y : W ∂variationMeasure volume W (s.indicator 1),
        ‖polarDensity volume (⊤ : Opens E) (s.indicator 1) (incl y)‖ = 1 := by
      rw [ae_iff]
      have hpre : {y : W | ¬‖polarDensity volume (⊤ : Opens E) (s.indicator 1) (incl y)‖ = 1} =
          incl ⁻¹' {z : (⊤ : Opens E) |
            ¬‖polarDensity volume (⊤ : Opens E) (s.indicator 1) z‖ = 1} := rfl
      rw [hpre, hcomap, hemb_incl.comap_apply]
      refine measure_mono_null (image_preimage_subset _ _) ?_
      exact ae_iff.mp (ae_norm_polarDensity_eq_one hloc hfin)
    exact (ae_restrict_of_ae hae1).mono fun _ h ↦ h.le
  refine (ae_eq_polarDensity hW_loc hW_fin hloc_σ fun φ ↦ ?_).symm
  let φ_top : 𝓓((⊤ : Opens E), E) := monoCLM ℝ φ
  have hdiv_eq : (fun x ↦ divergenceCLM φ x * s.indicator 1 x) =
      fun x ↦ divergenceCLM φ_top x * s.indicator 1 x := by
    ext x
    have hdiv := congrFun (divergenceCLM_monoCLM (le_top : W ≤ ⊤) φ) x
    simp only [φ_top, hdiv]
  rw [hdiv_eq, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hloc hfin φ_top]
  congr 1
  have hzero_out : ∀ z : (⊤ : Opens E), z ∉ ((↑) : (⊤ : Opens E) → E) ⁻¹' (W : Set E) →
      ⟪φ_top z, polarDensity volume (⊤ : Opens E) (s.indicator 1) z⟫ = 0 := by
    intro z hz
    have h0 : φ_top z.1 = 0 := by
      have : φ z.1 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (φ.tsupport_subset hmem)
      simpa [φ_top, monoCLM_apply] using this
    simp [h0]
  have hmeas_inner : Measurable (fun z : (⊤ : Opens E) ↦
      ⟪φ_top z, polarDensity volume (⊤ : Opens E) (s.indicator 1) z⟫) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((φ_top.continuous.comp continuous_subtype_val).measurable.prodMk measurable_polarDensity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out, ← hmap,
    integral_map hemb_incl.measurable.aemeasurable hmeas_inner.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [φ_top, monoCLM_apply, incl]

private lemma setAverage_polarDensity_eq_of_ae_eq_restrict {W : Opens E} {s t : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (ht : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) t)
    (hst : s =ᵐ[volume.restrict (W : Set E)] t) {z : E} {ρ : ℝ}
    (hball : closedBall z ρ ⊆ (W : Set E)) :
    (⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
      polarDensity volume (⊤ : Opens E) (s.indicator 1) y
        ∂variationMeasure volume (⊤ : Opens E) (s.indicator 1)) =
    (⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
      polarDensity volume (⊤ : Opens E) (t.indicator 1) y
        ∂variationMeasure volume (⊤ : Opens E) (t.indicator 1)) := by
  let incl : W → (⊤ : Opens E) := Opens.inclusion (le_top : W ≤ ⊤)
  have hemb : MeasurableEmbedding incl :=
    (Opens.isOpenEmbedding_of_le (le_top : W ≤ ⊤)).measurableEmbedding
  have hstep (r : Set E) (hr : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) r) :
      (⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
        polarDensity volume (⊤ : Opens E) (r.indicator 1) y
          ∂variationMeasure volume (⊤ : Opens E) (r.indicator 1)) =
      (⨍ y in ((↑) : W → E) ⁻¹' closedBall z ρ,
        polarDensity volume W (r.indicator 1) y
          ∂variationMeasure volume W (r.indicator 1)) := by
    have hloc := hr.locallyIntegrableOn
    have hfin := hr.2
    have hmap := map_inclusion_variationMeasure hloc hfin (le_top : W ≤ ⊤)
    have hmeas_b : MeasurableSet (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ) :=
      isClosed_closedBall.measurableSet.preimage measurable_subtype_coe
    have hsub : ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ ⊆
        ((↑) : (⊤ : Opens E) → E) ⁻¹' (W : Set E) := preimage_mono hball
    have hpre_eq : incl ⁻¹' (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ) =
        ((↑) : W → E) ⁻¹' closedBall z ρ := rfl
    have hmeas_eq :
        variationMeasure volume (⊤ : Opens E) (r.indicator 1)
          (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ) =
        variationMeasure volume W (r.indicator 1) (((↑) : W → E) ⁻¹' closedBall z ρ) := by
      have h1 := congrArg (fun μ : Measure (⊤ : Opens E) ↦
        μ (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ)) hmap
      rw [Measure.map_apply hemb.measurable hmeas_b, Measure.restrict_apply hmeas_b,
        inter_eq_left.mpr hsub, hpre_eq] at h1
      exact h1.symm
    have hint_eq :
        (∫ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
          polarDensity volume (⊤ : Opens E) (r.indicator 1) y
            ∂variationMeasure volume (⊤ : Opens E) (r.indicator 1)) =
        (∫ y in ((↑) : W → E) ⁻¹' closedBall z ρ,
          polarDensity volume (⊤ : Opens E) (r.indicator 1) (incl y)
            ∂variationMeasure volume W (r.indicator 1)) := by
      have h1 : (∫ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
          polarDensity volume (⊤ : Opens E) (r.indicator 1) y
            ∂((variationMeasure volume (⊤ : Opens E) (r.indicator 1)).restrict
              (((↑) : (⊤ : Opens E) → E) ⁻¹' (W : Set E)))) =
          ∫ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
            polarDensity volume (⊤ : Opens E) (r.indicator 1) y
              ∂variationMeasure volume (⊤ : Opens E) (r.indicator 1) := by
        rw [Measure.restrict_restrict hmeas_b, inter_eq_left.mpr hsub]
      rw [← h1, ← hmap, setIntegral_map hmeas_b measurable_polarDensity.aestronglyMeasurable
        hemb.measurable.aemeasurable, hpre_eq]
    rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hmeas_eq, hint_eq]
    congr 1
    exact setIntegral_congr_ae (isClosed_closedBall.measurableSet.preimage measurable_subtype_coe)
      ((ae_polarDensity_restrict_open hr).symm.mono fun y hy _ ↦ hy)
  rw [hstep s hs, hstep t ht]
  have hind : s.indicator (1 : E → ℝ) =ᵐ[volume.restrict (W : Set E)] t.indicator 1 :=
    hst.mono fun x hx ↦ by
      by_cases hxs : x ∈ s
      · simp [Set.indicator, hxs, hx.mp hxs]
      · simp [Set.indicator, hxs, mt hx.mpr hxs]
  have havg : (⨍ y in ((↑) : W → E) ⁻¹' closedBall z ρ,
        polarDensity volume W (s.indicator 1) y
          ∂variationMeasure volume W (s.indicator 1)) =
      (⨍ y in ((↑) : W → E) ⁻¹' closedBall z ρ,
        polarDensity volume W (t.indicator 1) y
          ∂variationMeasure volume W (s.indicator 1)) :=
    average_congr (ae_restrict_of_ae (polarDensity_congr_ae hind))
  rw [havg, variationMeasure_congr_ae hind]

/-- Two sets of locally finite perimeter on `⊤` agreeing a.e. on an open set `W` have identical
`reducedBoundary` on `W` and identical pointwise `outerNormal` at every `z ∈ ∂*s ∩ W`. -/
theorem mem_reducedBoundary_and_outerNormal_eq_of_ae_eq_restrict {W : Opens E} {s t : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (ht : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) t)
    (hst : s =ᵐ[volume.restrict (W : Set E)] t) {z : E} (hz : z ∈ (W : Set E)) :
    (z ∈ reducedBoundary volume (⊤ : Opens E) s ↔ z ∈ reducedBoundary volume (⊤ : Opens E) t) ∧
    (z ∈ reducedBoundary volume (⊤ : Opens E) s →
      outerNormal volume (⊤ : Opens E) s z = outerNormal volume (⊤ : Opens E) t z) := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp W.isOpen z hz
  have hev : (fun ρ : ℝ ↦
      ⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
        polarDensity volume (⊤ : Opens E) (s.indicator 1) y
          ∂variationMeasure volume (⊤ : Opens E) (s.indicator 1)) =ᶠ[𝓝[>] 0]
      (fun ρ : ℝ ↦
      ⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall z ρ,
        polarDensity volume (⊤ : Opens E) (t.indicator 1) y
          ∂variationMeasure volume (⊤ : Opens E) (t.indicator 1)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    exact setAverage_polarDensity_eq_of_ae_eq_restrict hs ht hst
      ((closedBall_subset_ball hρ.2).trans hδW)
  refine ⟨?_, fun hzs ↦ ?_⟩
  · simp only [mem_reducedBoundary, Opens.mem_top, true_and]
    exact exists_congr fun ν ↦ and_congr_right fun _ ↦ tendsto_congr' hev
  · have htend := (tendsto_setAverage_polarDensity hzs).congr' hev
    simpa using (outerNormal_eq_of_tendsto htend).symm

end LocalAgreement

section SmoothChart

variable {m : ℕ}

/-- A local `C⁴` minimal graphical chart on a set `s ⊆ ℝ^{m+1}`: after translating by `base`,
dilating by `scale`, and rotating by `rot`, `s` coincides a.e. inside `openCylinder radius height`
with the subgraph of a `C⁴` minimal function `fn` on `ball 0 radius`, and its `perimeterSupport`
coincides with the graph of `fn`. -/
structure SmoothMinimalChart (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) where
  /-- Translation origin of the chart in `ℝ^{m+1}`. -/
  base : EuclideanSpace ℝ (Fin (m + 1))
  /-- Positive spatial dilation scale of the chart. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- Orthogonal rotation carrying chart coordinates into ambient directions. -/
  rot : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))
  /-- Local `C⁴` minimal height function over `ball 0 radius`. -/
  fn : EuclideanSpace ℝ (Fin m) → ℝ
  /-- Positive horizontal radius of the graphical ball. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Positive vertical half-height of the enclosing cylinder. -/
  height : ℝ
  height_pos : 0 < height
  contDiff : ContDiffOn ℝ 4 fn (ball 0 radius)
  fn_bound : ∀ y ∈ ball 0 radius, |fn y| < height / 2
  minimal : ∀ y ∈ ball 0 radius, graphMeanCurvature fn y = 0
  support_eq :
    perimeterSupport (⊤ : Opens _)
      (rot ⁻¹' ((scale • ·) ⁻¹' ((· + base) ⁻¹' s))) ∩ openCylinder radius height =
      graphImmersion fn '' ball 0 radius
  ae_subgraph :
    volume (((rot ⁻¹' ((scale • ·) ⁻¹' ((· + base) ⁻¹' s))) ∆ graphSubgraph fn) ∩
      openCylinder radius height) = 0

namespace SmoothMinimalChart

variable {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- Pullback of `s` into chart coordinates. -/
def pullback (c : SmoothMinimalChart s) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  c.rot ⁻¹' ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s))

/-- Ambient similarity carrying chart coordinates into `ℝ^{m+1}`. -/
def sim (c : SmoothMinimalChart s) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  c.base + c.scale • c.rot w

/-- Inverse ambient similarity carrying `ℝ^{m+1}` back into chart coordinates. -/
noncomputable def simInv (c : SmoothMinimalChart s) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  c.rot.symm (c.scale⁻¹ • (z - c.base))

/-- Graphical parametrization of the regular surface inside the chart. -/
noncomputable def map (c : SmoothMinimalChart s) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  c.sim (graphImmersion c.fn y)

/-- Horizontal chart coordinate map `ℝ^{m+1} → ℝᵐ`. -/
noncomputable def coord (c : SmoothMinimalChart s) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  projInit m (c.simInv z)

/-- Open domain of the chart in `ℝ^{m+1}`. -/
def openDom (c : SmoothMinimalChart s) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  c.sim '' openCylinder c.radius c.height

@[simp] lemma simInv_sim (c : SmoothMinimalChart s) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    c.simInv (c.sim w) = w := by
  simp [simInv, sim, inv_smul_smul₀ c.scale_pos.ne']

@[simp] lemma sim_simInv (c : SmoothMinimalChart s) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    c.sim (c.simInv z) = z := by
  simp [simInv, sim, smul_inv_smul₀ c.scale_pos.ne']

@[simp] lemma coord_map (c : SmoothMinimalChart s) (y : EuclideanSpace ℝ (Fin m)) :
    c.coord (c.map y) = y := by
  simp [coord, map]

lemma sim_eq (c : SmoothMinimalChart s) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    c.sim w = c.base + c.scale • c.rot w := by rfl

lemma simInv_eq (c : SmoothMinimalChart s) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    c.simInv z = c.rot.symm (c.scale⁻¹ • (z - c.base)) := by rfl

lemma coord_eq (c : SmoothMinimalChart s) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    c.coord z = projInit m (c.simInv z) := by rfl

lemma map_eq (c : SmoothMinimalChart s) (y : EuclideanSpace ℝ (Fin m)) :
    c.map y = c.base + c.scale • c.rot (graphImmersion c.fn y) := by rfl

/-- The chart similarity `c.sim` packaged as a homeomorphism of `ℝ^{m+1}`. -/
noncomputable def simHomeo (c : SmoothMinimalChart s) :
    Homeomorph (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin (m + 1))) where
  toFun := c.sim
  invFun := c.simInv
  left_inv := c.simInv_sim
  right_inv := c.sim_simInv
  continuous_toFun := continuous_const.add (c.rot.continuous.const_smul c.scale)
  continuous_invFun := c.rot.symm.continuous.comp
    ((continuous_id.sub continuous_const).const_smul c.scale⁻¹)

lemma isOpen_openDom (c : SmoothMinimalChart s) : IsOpen c.openDom := by
  change IsOpen (c.simHomeo '' openCylinder c.radius c.height)
  exact c.simHomeo.isOpenMap _ (isOpen_openCylinder c.radius c.height)

lemma mem_openDom_iff (c : SmoothMinimalChart s) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ c.openDom ↔ c.simInv z ∈ openCylinder c.radius c.height := by
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro hz; exact ⟨c.simInv z, hz, c.sim_simInv z⟩

lemma graphImmersion_mem_openCylinder (c : SmoothMinimalChart s) {ρ : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ ball 0 ρ) (hyR : y ∈ ball 0 c.radius) :
    graphImmersion c.fn y ∈ openCylinder ρ c.height := by
  rw [← graphSplitCLE_eq_graphImmersion, graphSplitCLE_mem_openCylinder_iff]
  have hbd := abs_lt.mp (c.fn_bound y hyR)
  exact ⟨hy, by linarith [c.height_pos, hbd.1], by linarith [c.height_pos, hbd.2]⟩

lemma map_mem_openDom (c : SmoothMinimalChart s) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ ball 0 c.radius) : c.map y ∈ c.openDom := by
  exact ⟨graphImmersion c.fn y, c.graphImmersion_mem_openCylinder hy hy, rfl⟩

lemma mem_perimeterSupport_pullback_iff (c : SmoothMinimalChart s)
    {w : EuclideanSpace ℝ (Fin (m + 1))} :
    w ∈ perimeterSupport (⊤ : Opens _) c.pullback ↔
      c.sim w ∈ perimeterSupport (⊤ : Opens _) s := by
  dsimp only [pullback, sim]
  rw [mem_perimeterSupport_preimage_lie c.rot c.rot.measurePreserving,
    mem_perimeterSupport_preimage_smul c.scale_pos,
    mem_perimeterSupport_preimage_addRight, add_comm c.base]

lemma support_inter_openDom (c : SmoothMinimalChart s) :
    perimeterSupport (⊤ : Opens _) s ∩ c.openDom = c.map '' ball 0 c.radius := by
  ext z
  constructor
  · rintro ⟨hzs, w, hw, rfl⟩
    have hw' : w ∈ perimeterSupport (⊤ : Opens _) c.pullback ∩ openCylinder c.radius c.height :=
      ⟨c.mem_perimeterSupport_pullback_iff.mpr hzs, hw⟩
    dsimp only [pullback] at hw'
    rw [c.support_eq] at hw'
    obtain ⟨y, hy, rfl⟩ := hw'
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hw : graphImmersion c.fn y ∈
        perimeterSupport (⊤ : Opens _) c.pullback ∩ openCylinder c.radius c.height := by
      dsimp only [pullback]; rw [c.support_eq]; exact ⟨y, hy, rfl⟩
    exact ⟨c.mem_perimeterSupport_pullback_iff.mp hw.1, c.map_mem_openDom hy⟩

lemma mem_reducedBoundary_pullback_iff (c : SmoothMinimalChart s)
    {w : EuclideanSpace ℝ (Fin (m + 1))} :
    w ∈ reducedBoundary volume (⊤ : Opens _) c.pullback ↔
      c.sim w ∈ reducedBoundary volume (⊤ : Opens _) s := by
  dsimp only [pullback, sim]
  have h1 := mem_reducedBoundary_preimage_lie c.rot c.rot.measurePreserving
    (Ω := (⊤ : Opens _)) (s := (c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) (x := w)
  change w ∈ reducedBoundary volume (⊤ : Opens _) _ ↔ _ at h1
  have h2 := mem_reducedBoundary_preimage_smul (E := EuclideanSpace ℝ (Fin (m + 1))) c.scale_pos
    (s := (· + c.base) ⁻¹' s) (x := c.rot w)
  have h3 := mem_reducedBoundary_preimage_addRight (μ := volume) c.base
    (Ω := (⊤ : Opens _)) (s := s) (x := c.scale • c.rot w)
  change c.scale • c.rot w ∈ reducedBoundary volume (⊤ : Opens _) _ ↔ _ at h3
  rw [h1, h2, h3, add_comm c.base]

lemma outerNormal_pullback (c : SmoothMinimalChart s) {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : c.sim w ∈ reducedBoundary volume (⊤ : Opens _) s) :
    outerNormal volume (⊤ : Opens _) c.pullback w =
      c.rot.symm (outerNormal volume (⊤ : Opens _) s (c.sim w)) := by
  dsimp only [pullback, sim] at hw ⊢
  have hw3 : c.scale • c.rot w + c.base ∈ reducedBoundary volume (⊤ : Opens _) s := by
    rwa [add_comm c.base] at hw
  have hw2 : c.scale • c.rot w ∈ reducedBoundary volume (⊤ : Opens _) ((· + c.base) ⁻¹' s) := by
    have h := mem_reducedBoundary_preimage_addRight (μ := volume) c.base
      (Ω := (⊤ : Opens _)) (s := s) (x := c.scale • c.rot w)
    change c.scale • c.rot w ∈ reducedBoundary volume (⊤ : Opens _) _ ↔ _ at h
    exact h.mpr hw3
  have hw1 : c.rot w ∈
      reducedBoundary volume (⊤ : Opens _) ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) :=
    (mem_reducedBoundary_preimage_smul c.scale_pos).mpr hw2
  have hon1 := outerNormal_preimage_lie c.rot c.rot.measurePreserving
    (Ω := (⊤ : Opens _)) (s := (c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) hw1
  change outerNormal volume (⊤ : Opens _) _ w = _ at hon1
  have hon2 := outerNormal_preimage_smul c.scale_pos hw2
  have hon3 := outerNormal_preimage_addRight (μ := volume) c.base (Ω := (⊤ : Opens _)) hw3
  change outerNormal volume (⊤ : Opens _) _ _ = _ at hon3
  rw [hon1, hon2, hon3, add_comm c.base]

private lemma hasLocallyFinitePerimeterOn_pullback (c : SmoothMinimalChart s)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens _) c.pullback := by
  let topO : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⊤
  have h1 : HasLocallyFinitePerimeterOn volume topO ((· + c.base) ⁻¹' s) := by
    refine ⟨?_, fun K hK _ ↦ ?_⟩
    · have hmeas : NullMeasurableSet (((· + c.base) ⁻¹' s) ∩ (topO : Set _)) volume := by
        have hpre : ((· + c.base) ⁻¹' s) ∩ (topO : Set _) =
            (· + c.base) ⁻¹' (s ∩ (topO : Set _)) := by ext x; simp [topO]
        rw [hpre]
        exact hs.nullMeasurableSet_inter.preimage
          (measurePreserving_add_right volume c.base).quasiMeasurePreserving
      exact locallyIntegrableOn_indicator_const
        ((MeasureTheory.nullMeasurableSet_restrict MeasurableSet.univ.nullMeasurableSet).mpr hmeas)
        1
    · obtain ⟨U, hKU, hUfin⟩ := hs.2 (K.image (· + c.base))
        (hK.image (continuous_add_const c.base)) (subset_univ _)
      let V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
        ⟨(· + c.base) ⁻¹' (U : Set _), U.isOpen.preimage (continuous_add_const c.base)⟩
      refine ⟨V, fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
      rw [← perimeter_def, perimeter_preimage_add_right (Ω := U) (V := V) (fun _ hx ↦ hx)
        (fun y hy ↦ by change y - c.base + c.base ∈ U; simpa using hy)]
      rwa [← perimeter_def] at hUfin
  have h2 : HasLocallyFinitePerimeterOn volume topO
      ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) := by
    have hqmp : QuasiMeasurePreserving (c.scale • · : EuclideanSpace ℝ (Fin (m + 1)) → _)
        volume volume := by
      refine ⟨(continuous_const_smul c.scale).measurable.aemeasurable,
        Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
      rw [Measure.map_apply (continuous_const_smul c.scale).measurable hA,
        Measure.addHaar_preimage_smul volume c.scale_pos.ne' A, hA0, mul_zero]
    refine ⟨?_, fun K hK _ ↦ ?_⟩
    · have hmeas : NullMeasurableSet
          (((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) ∩ (topO : Set _)) volume := by
        have hpre : ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) ∩ (topO : Set _) =
            (c.scale • ·) ⁻¹' (((· + c.base) ⁻¹' s) ∩ (topO : Set _)) := by ext x; simp [topO]
        rw [hpre]
        exact h1.nullMeasurableSet_inter.preimage hqmp
      exact locallyIntegrableOn_indicator_const
        ((MeasureTheory.nullMeasurableSet_restrict MeasurableSet.univ.nullMeasurableSet).mpr hmeas)
        1
    · obtain ⟨U, hKU, hUfin⟩ := h1.2 (K.image (c.scale • ·))
        (hK.image (continuous_const_smul c.scale)) (subset_univ _)
      let V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
        ⟨(c.scale • ·) ⁻¹' (U : Set _), U.isOpen.preimage (continuous_const_smul c.scale)⟩
      refine ⟨V, fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
      rw [← perimeter_def, perimeter_preimage_smul (Ω := U) (V := V) (fun _ hx ↦ hx)
        (fun y hy ↦ by
          change c.scale • (c.scale⁻¹ • y) ∈ U
          simpa [smul_inv_smul₀ c.scale_pos.ne'] using hy)]
      rw [← perimeter_def] at hUfin
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin
  refine ⟨?_, fun K hK _ ↦ ?_⟩
  · have hmeas : NullMeasurableSet (c.pullback ∩ (topO : Set _)) volume := by
      have hpre : c.pullback ∩ (topO : Set _) =
          c.rot ⁻¹' (((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' s)) ∩ (topO : Set _)) := by
        ext x; simp [pullback, topO]
      rw [hpre]
      exact h2.nullMeasurableSet_inter.preimage c.rot.measurePreserving.quasiMeasurePreserving
    exact locallyIntegrableOn_indicator_const
      ((MeasureTheory.nullMeasurableSet_restrict MeasurableSet.univ.nullMeasurableSet).mpr hmeas) 1
  · obtain ⟨U, hKU, hUfin⟩ := h2.2 (K.image c.rot) (hK.image c.rot.continuous) (subset_univ _)
    let V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
      ⟨c.rot ⁻¹' (U : Set _), U.isOpen.preimage c.rot.continuous⟩
    refine ⟨V, fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
    dsimp only [pullback]
    rw [← perimeter_def, LinearIsometryEquiv.perimeter_preimage c.rot c.rot.measurePreserving
      (Ω := U) (V := V) (fun _ hx ↦ hx)
      (fun y hy ↦ by change c.rot (c.rot.symm y) ∈ U; simpa using hy)]
    rwa [← perimeter_def] at hUfin

/-- Smooth global `C⁴` cutoff extension of `c.fn` agreeing with `c.fn` on `ball 0 ρ`
(`0 < ρ < c.radius`). -/
private lemma exists_cutoff_fn (c : SmoothMinimalChart s) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρR : ρ < c.radius) :
    ∃ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 4 u ∧ EqOn u c.fn (ball 0 ρ) := by
  let ρ' : ℝ := (ρ + c.radius) / 2
  have hρρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'R : ρ' < c.radius := by dsimp [ρ']; linarith
  have hsq : ρ ^ 2 < ρ' ^ 2 := by nlinarith
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ smoothStepDown (ρ ^ 2) (ρ' ^ 2) (‖y‖ ^ 2)
  have hχ_cd : ContDiff ℝ 4 χ :=
    ((contDiff_smoothStepDown (ρ ^ 2) (ρ' ^ 2)).of_le (by simp)).comp (contDiff_norm_sq ℝ)
  have hχ_supp : tsupport χ ⊆ ball 0 ρ' := tsupport_smoothStepDown_norm_sq_subset hρ0 hρρ'
  refine ⟨fun y ↦ χ y * c.fn y, ?_, fun y hy ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius
    · exact hχ_cd.contDiffAt.mul (c.contDiff.contDiffAt (isOpen_ball.mem_nhds hyR))
    · have hnot : y ∉ tsupport χ := fun hm ↦ hyR (ball_subset_ball hρ'R.le (hχ_supp hm))
      have hev : (fun x ↦ χ x * c.fn x) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hle : ‖y‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
    simp [χ, smoothStepDown_eq_one hsq hle]

/-- Shared local a.e. equality between `c.pullback` and `graphSubgraph u` on
`openCylinder ρ c.height` whenever `u` agrees with `c.fn` on `ball 0 ρ` (`ρ ≤ c.radius`). -/
private lemma pullback_ae_eq_graphSubgraph_cutoff (c : SmoothMinimalChart s) {ρ : ℝ}
    (hρR : ρ ≤ c.radius) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu_eq : EqOn u c.fn (ball 0 ρ)) :
    c.pullback =ᵐ[volume.restrict (openCylinder ρ c.height)] graphSubgraph u := by
  have hmem_cyl (r : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
      z ∈ openCylinder r c.height ↔
        projInit m z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r ∧
          z (Fin.last m) ∈ Ioo (-c.height) c.height := by
    have h := graphSplitCLE_mem_openCylinder_iff (n := m) (r := r) (h := c.height)
      (x := projInit m z) (t := z (Fin.last m))
    rwa [graphSplitCLE_projInit_last] at h
  have hsubW : openCylinder ρ c.height ⊆ openCylinder c.radius c.height := fun z hz ↦
    (hmem_cyl c.radius z).mpr ⟨ball_subset_ball hρR ((hmem_cyl ρ z).mp hz).1,
      ((hmem_cyl ρ z).mp hz).2⟩
  have hsub_ae : (c.pullback ∆ graphSubgraph u) ∩ openCylinder ρ c.height ⊆
      (c.pullback ∆ graphSubgraph c.fn) ∩ openCylinder c.radius c.height := by
    intro z hz
    refine ⟨?_, hsubW hz.2⟩
    have hproj : projInit m z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ρ := ((hmem_cyl ρ z).mp hz.2).1
    have hsub_iff : z ∈ graphSubgraph u ↔ z ∈ graphSubgraph c.fn := by
      simp [hu_eq hproj]
    rcases hz.1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl ⟨h1', mt hsub_iff.mpr h2'⟩
    · exact Or.inr ⟨hsub_iff.mp h1', h2'⟩
  have hzero : volume ((c.pullback ∆ graphSubgraph u) ∩ openCylinder ρ c.height) = 0 :=
    measure_mono_null hsub_ae c.ae_subgraph
  rw [MeasureTheory.ae_eq_set]
  have hmeas_cyl : MeasurableSet (openCylinder (n := m) ρ c.height) :=
    (isOpen_openCylinder (n := m) ρ c.height).measurableSet
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_apply' hmeas_cyl]
    exact measure_mono_null
      (show (c.pullback \ graphSubgraph u) ∩ openCylinder ρ c.height ⊆
        (c.pullback ∆ graphSubgraph u) ∩ openCylinder ρ c.height from
          fun _ hz ↦ ⟨Or.inl hz.1, hz.2⟩) hzero
  · rw [Measure.restrict_apply' hmeas_cyl]
    exact measure_mono_null
      (show (graphSubgraph u \ c.pullback) ∩ openCylinder ρ c.height ⊆
        (c.pullback ∆ graphSubgraph u) ∩ openCylinder ρ c.height from
          fun _ hz ↦ ⟨Or.inr hz.1, hz.2⟩) hzero

private lemma aemeasurable_graphImmersion_ball (c : SmoothMinimalChart s) {ρ : ℝ}
    (hρR : ρ ≤ c.radius) :
    AEMeasurable (graphImmersion c.fn)
      ((volume.restrict (ball 0 ρ)).withDensity
        fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) := by
  have hcont_on : ContinuousOn (graphImmersion c.fn) (ball 0 ρ) := by
    have heq : graphImmersion c.fn = fun y ↦ graphSplitCLE m (y, c.fn y) :=
      funext fun y ↦ (graphSplitCLE_eq_graphImmersion c.fn y).symm
    rw [heq]
    exact (graphSplitCLE m).continuous.comp_continuousOn
      (continuousOn_id.prodMk (c.contDiff.continuousOn.mono (ball_subset_ball hρR)))
  exact (hcont_on.aemeasurable measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)

/-- At every point `y ∈ ball 0 c.radius`, `c.map y` lies in the reduced boundary of `s` and its
pointwise outer normal is `c.rot (graphUpwardNormal c.fn y)`. -/
theorem mem_reducedBoundary_and_outerNormal (c : SmoothMinimalChart s)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ ball 0 c.radius) :
    c.map y ∈ reducedBoundary volume (⊤ : Opens _) s ∧
    outerNormal volume (⊤ : Opens _) s (c.map y) = c.rot (graphUpwardNormal c.fn y) := by
  let ρ : ℝ := (‖y‖ + c.radius) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg y, c.radius_pos]
  have hρR : ρ < c.radius := by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hy]
  have hyρ : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ρ := by
    rw [mem_ball_zero_iff]; dsimp [ρ]; linarith [mem_ball_zero_iff.mp hy]
  obtain ⟨u, hu_cd, hu_eq⟩ := c.exists_cutoff_fn hρ0 hρR
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  let W : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨openCylinder ρ c.height, isOpen_openCylinder ρ c.height⟩
  have hae : c.pullback =ᵐ[volume.restrict (W : Set _)] graphSubgraph u :=
    c.pullback_ae_eq_graphSubgraph_cutoff hρR.le hu_eq
  have hgi_eq : graphImmersion u y = graphImmersion c.fn y := by
    rw [← graphSplitCLE_eq_graphImmersion, ← graphSplitCLE_eq_graphImmersion, hu_eq hyρ]
  have hwW : graphImmersion c.fn y ∈ (W : Set _) :=
    c.graphImmersion_mem_openCylinder hyρ hy
  have hloc_pb := c.hasLocallyFinitePerimeterOn_pullback hs
  have hloc_u := hasLocallyFinitePerimeterOn_graphSubgraph hu2
  obtain ⟨hiff, hnorm_eq⟩ := mem_reducedBoundary_and_outerNormal_eq_of_ae_eq_restrict
    hloc_pb hloc_u hae hwW
  obtain ⟨hmem_u, hnorm_u⟩ := mem_reducedBoundary_and_outerNormal_graphSubgraph hu2 y
  rw [hgi_eq] at hmem_u hnorm_u
  have hmem_pb : graphImmersion c.fn y ∈ reducedBoundary volume (⊤ : Opens _) c.pullback :=
    hiff.mpr hmem_u
  have hmem_s : c.map y ∈ reducedBoundary volume (⊤ : Opens _) s :=
    c.mem_reducedBoundary_pullback_iff.mp hmem_pb
  refine ⟨hmem_s, ?_⟩
  have hgrad_eq : ∇ u y = ∇ c.fn y := by
    have hev : u =ᶠ[𝓝 y] c.fn := by
      filter_upwards [isOpen_ball.mem_nhds hyρ] with x hx
      exact hu_eq hx
    have hfd : fderiv ℝ u y = fderiv ℝ c.fn y := hev.fderiv_eq
    ext i
    rw [gradient_euclidean_apply, gradient_euclidean_apply, hfd]
  have hN_eq : graphUpwardNormal u y = graphUpwardNormal c.fn y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      simp [graphAreaElement_apply, hgrad_eq]
  have hpb_norm := c.outerNormal_pullback hmem_s
  rw [hnorm_eq hmem_pb, hnorm_u, hN_eq] at hpb_norm
  exact (c.rot.symm_apply_eq.mp hpb_norm.symm)

lemma reducedBoundary_inter_openDom (c : SmoothMinimalChart s)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s) :
    reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom = c.map '' ball 0 c.radius := by
  refine subset_antisymm ?_ ?_
  · rw [← c.support_inter_openDom]
    exact inter_subset_inter_left _ reducedBoundary_subset_perimeterSupport
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(c.mem_reducedBoundary_and_outerNormal hs hy).1, c.map_mem_openDom hy⟩

/-- Exact Hausdorff measure identification on a `SmoothMinimalChart` open domain. -/
theorem restrict_reducedBoundary_openDom (c : SmoothMinimalChart s)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s) :
    μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom) =
      Measure.map c.map
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y)) := by
  -- Step 1: Measure formula for `c.pullback` on each sub-cylinder `openCylinder ρ c.height`.
  have hpb_sub (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ < c.radius) :
      μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) c.pullback ∩
          openCylinder ρ c.height) =
        Measure.map (graphImmersion c.fn)
          ((volume.restrict (ball 0 ρ)).withDensity
            fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) := by
    obtain ⟨u, hu_cd, hu_eq⟩ := c.exists_cutoff_fn hρ0 hρR
    have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    let W : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
      ⟨openCylinder ρ c.height, isOpen_openCylinder ρ c.height⟩
    have hae : c.pullback =ᵐ[volume.restrict (W : Set _)] graphSubgraph u :=
      c.pullback_ae_eq_graphSubgraph_cutoff hρR.le hu_eq
    have hset_eq : reducedBoundary volume (⊤ : Opens _) c.pullback ∩ (W : Set _) =
        (W : Set _) ∩ reducedBoundary volume (⊤ : Opens _) (graphSubgraph u) := by
      ext z
      refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hz2, (mem_reducedBoundary_and_outerNormal_eq_of_ae_eq_restrict
        (c.hasLocallyFinitePerimeterOn_pullback hs) (hasLocallyFinitePerimeterOn_graphSubgraph hu2)
        hae hz2).1.mp hz1⟩,
        fun ⟨hz2, hz1⟩ ↦ ⟨(mem_reducedBoundary_and_outerNormal_eq_of_ae_eq_restrict
        (c.hasLocallyFinitePerimeterOn_pullback hs) (hasLocallyFinitePerimeterOn_graphSubgraph hu2)
        hae hz2).1.mpr hz1, hz2⟩⟩
    have hgi_pre : graphImmersion u ⁻¹' (W : Set _) = ball 0 ρ := by
      ext y
      change graphImmersion u y ∈ openCylinder ρ c.height ↔ y ∈ ball 0 ρ
      rw [← graphSplitCLE_eq_graphImmersion, graphSplitCLE_mem_openCylinder_iff]
      refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
      rw [hu_eq hy]
      have hbd := abs_lt.mp (c.fn_bound y (ball_subset_ball hρR.le hy))
      exact ⟨by linarith [c.height_pos, hbd.1], by linarith [c.height_pos, hbd.2]⟩
    have hgrad_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ρ,
        graphAreaElement u y = graphAreaElement c.fn y := fun y hy ↦ by
      have hev : u =ᶠ[𝓝 y] c.fn := by
        filter_upwards [isOpen_ball.mem_nhds hy] with x hx; exact hu_eq hx
      have hgr : ∇ u y = ∇ c.fn y := by
        ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply, hev.fderiv_eq]
      simp [graphAreaElement_apply, hgr]
    ext A hA
    have hpre_eq : (graphImmersion c.fn) ⁻¹' A ∩ ball 0 ρ =
        (graphImmersion u) ⁻¹' A ∩ ball 0 ρ := by
      ext y; simp only [mem_inter_iff, mem_preimage]
      refine and_congr_left fun hy ↦ ?_
      rw [← graphSplitCLE_eq_graphImmersion, ← graphSplitCLE_eq_graphImmersion, hu_eq hy]
    have hmeas_pre : MeasurableSet ((graphImmersion c.fn) ⁻¹' A ∩ ball 0 ρ) := by
      rw [hpre_eq]
      exact ((measurableEmbedding_graphImmersion hu2.continuous).measurable hA).inter
        measurableSet_ball
    rw [show reducedBoundary volume (⊤ : Opens _) c.pullback ∩ openCylinder ρ c.height =
        (W : Set _) ∩ reducedBoundary volume (⊤ : Opens _) (graphSubgraph u) from hset_eq,
      ← Measure.restrict_restrict W.isOpen.measurableSet,
      restrict_reducedBoundary_graphSubgraph_eq_map hu2,
      Measure.restrict_apply hA,
      Measure.map_apply (measurableEmbedding_graphImmersion hu2.continuous).measurable
        (hA.inter W.isOpen.measurableSet),
      preimage_inter, hgi_pre,
      Measure.map_apply_of_aemeasurable (c.aemeasurable_graphImmersion_ball hρR.le) hA,
      withDensity_apply _ (((measurableEmbedding_graphImmersion hu2.continuous).measurable hA).inter
        measurableSet_ball),
      ← restrict_withDensity measurableSet_ball,
      Measure.restrict_apply' measurableSet_ball,
      withDensity_apply _ hmeas_pre, hpre_eq]
    refine setLIntegral_congr_fun
      (((measurableEmbedding_graphImmersion hu2.continuous).measurable hA).inter measurableSet_ball)
      fun y hy ↦ ?_
    rw [hgrad_eq y hy.2]
  -- Step 2: Exhaust `ball 0 c.radius` by `ρ k = c.radius * (1 - (k + 2)⁻¹)`.
  let ρseq : ℕ → ℝ := fun k ↦ c.radius * (1 - ((k + 2 : ℕ) : ℝ)⁻¹)
  have hρ_pos (k : ℕ) : 0 < ρseq k := by
    have hk : ((k + 2 : ℕ) : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < k + 2))
    exact mul_pos c.radius_pos (sub_pos.mpr hk)
  have hρ_lt (k : ℕ) : ρseq k < c.radius := by
    have hk : 0 < ((k + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    dsimp [ρseq]; nlinarith [c.radius_pos]
  have hρ_mono : Monotone ρseq := fun i j hij ↦ by
    dsimp [ρseq]
    have hinv : ((j + 2 : ℕ) : ℝ)⁻¹ ≤ ((i + 2 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    nlinarith [c.radius_pos]
  have hball_union : ⋃ k : ℕ, ball (0 : EuclideanSpace ℝ (Fin m)) (ρseq k) = ball 0 c.radius := by
    ext y; simp only [mem_iUnion, mem_ball_zero_iff]
    constructor
    · rintro ⟨k, hk⟩; exact hk.trans (hρ_lt k)
    · intro hy
      obtain ⟨N, hN⟩ := exists_nat_gt (c.radius / (c.radius - ‖y‖))
      refine ⟨N, ?_⟩
      have hpos : 0 < c.radius - ‖y‖ := sub_pos.mpr hy
      have hN' : c.radius / (c.radius - ‖y‖) < ((N + 2 : ℕ) : ℝ) := by
        have : (N : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < N + 2)
        linarith
      have h1 : c.radius * ((N + 2 : ℕ) : ℝ)⁻¹ < c.radius - ‖y‖ := by
        rw [div_lt_iff₀ hpos] at hN'
        have hNpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
        rw [← div_eq_mul_inv, div_lt_iff₀ hNpos]; linarith
      dsimp [ρseq]; linarith
  have hcyl_union : ⋃ k : ℕ, openCylinder (n := m) (ρseq k) c.height =
      openCylinder (n := m) c.radius c.height := by
    ext z
    have hmem (r : ℝ) : z ∈ openCylinder r c.height ↔
        projInit m z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r ∧
          z (Fin.last m) ∈ Ioo (-c.height) c.height := by
      have h := graphSplitCLE_mem_openCylinder_iff (n := m) (r := r) (h := c.height)
        (x := projInit m z) (t := z (Fin.last m))
      rwa [graphSplitCLE_projInit_last] at h
    simp only [mem_iUnion, hmem]
    rw [exists_and_right, ← mem_iUnion, hball_union]
  have hpb_full :
      μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) c.pullback ∩
          openCylinder c.radius c.height) =
        Measure.map (graphImmersion c.fn)
          ((volume.restrict (ball 0 c.radius)).withDensity
            fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) := by
    ext A hA
    have h1 : (μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) c.pullback ∩
          openCylinder c.radius c.height)) A =
        ⨆ k : ℕ, (μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) c.pullback ∩
          openCylinder (ρseq k) c.height)) A := by
      rw [Measure.restrict_apply hA, ← hcyl_union, inter_iUnion, inter_iUnion]
      have hmono_set : Monotone (fun k : ℕ ↦
          A ∩ (reducedBoundary volume (⊤ : Opens _) c.pullback ∩
            openCylinder (ρseq k) c.height)) := fun i j hij z hz ↦ by
        refine ⟨hz.1, hz.2.1, ?_⟩
        have h1' := graphSplitCLE_mem_openCylinder_iff (n := m) (r := ρseq i) (h := c.height)
          (x := projInit m z) (t := z (Fin.last m))
        rw [graphSplitCLE_projInit_last] at h1'
        have h2' := graphSplitCLE_mem_openCylinder_iff (n := m) (r := ρseq j) (h := c.height)
          (x := projInit m z) (t := z (Fin.last m))
        rw [graphSplitCLE_projInit_last] at h2'
        exact h2'.mpr ⟨ball_subset_ball (hρ_mono hij) (h1'.mp hz.2.2).1, (h1'.mp hz.2.2).2⟩
      rw [hmono_set.measure_iUnion]
      exact iSup_congr fun k ↦ (Measure.restrict_apply hA).symm
    have h2 : (Measure.map (graphImmersion c.fn)
          ((volume.restrict (ball 0 c.radius)).withDensity
            fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y))) A =
        ⨆ k : ℕ, (Measure.map (graphImmersion c.fn)
          ((volume.restrict (ball 0 (ρseq k))).withDensity
            fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y))) A := by
      rw [Measure.map_apply_of_aemeasurable (c.aemeasurable_graphImmersion_ball le_rfl) hA]
      have hmon_ball : Monotone (fun k : ℕ ↦
          (graphImmersion c.fn) ⁻¹' A ∩ ball (0 : EuclideanSpace ℝ (Fin m)) (ρseq k)) :=
        fun i j hij ↦ inter_subset_inter_right _ (ball_subset_ball (hρ_mono hij))
      have hwd_eq : ∀ k : ℕ,
          (Measure.map (graphImmersion c.fn)
            ((volume.restrict (ball 0 (ρseq k))).withDensity
              fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y))) A =
          ((volume.restrict (ball 0 c.radius)).withDensity
            fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y))
            ((graphImmersion c.fn) ⁻¹' A ∩ ball 0 (ρseq k)) := fun k ↦ by
        rw [Measure.map_apply_of_aemeasurable (c.aemeasurable_graphImmersion_ball (hρ_lt k).le) hA,
          ← Measure.restrict_restrict_of_subset (ball_subset_ball (hρ_lt k).le),
          ← restrict_withDensity measurableSet_ball,
          Measure.restrict_apply' measurableSet_ball]
      simp_rw [hwd_eq]
      rw [← hmon_ball.measure_iUnion, ← inter_iUnion, hball_union,
        ← Measure.restrict_apply' measurableSet_ball,
        restrict_withDensity measurableSet_ball,
        Measure.restrict_restrict_of_subset Subset.rfl]
    rw [h1, h2]
    exact iSup_congr fun k ↦
      congrArg (fun μ : Measure _ ↦ μ A) (hpb_sub (ρseq k) (hρ_pos k) (hρ_lt k))
  -- Step 3: Push forward from `c.pullback` to `s` along the similarity `c.sim`.
  have hsim_meas : Measurable c.sim := c.simHomeo.continuous.measurable
  have hsim_map : Measure.map c.sim μHE[m] = ENNReal.ofReal (c.scale ^ m)⁻¹ • μHE[m] := by
    ext A hA
    rw [Measure.map_apply hsim_meas hA, smul_apply, smul_eq_mul]
    have himg : c.sim '' (c.sim ⁻¹' A) = A := image_preimage_eq A c.simHomeo.surjective
    have hstep : μHE[m] (c.sim '' (c.sim ⁻¹' A)) =
        ENNReal.ofReal (c.scale ^ m) * μHE[m] (c.sim ⁻¹' A) := by
      have hdecomp : c.sim '' (c.sim ⁻¹' A) =
          (· + c.base) '' ((c.scale • ·) '' (c.rot '' (c.sim ⁻¹' A))) := by
        ext z
        simp only [mem_image, sim, add_comm c.base]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨c.scale • c.rot w, ⟨c.rot w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      rw [hdecomp, (isometry_add_right c.base).euclideanHausdorffMeasure_image]
      have hsm := Measure.euclideanHausdorffMeasure_smul₀ (E := EuclideanSpace ℝ (Fin (m + 1))) m
        c.scale_pos.ne' (c.rot '' (c.sim ⁻¹' A))
      rw [← Set.image_smul] at hsm
      rw [hsm, c.rot.isometry.euclideanHausdorffMeasure_image, ENNReal.smul_def, smul_eq_mul,
        ← Real.toNNReal_eq_nnNorm_of_nonneg c.scale_pos.le,
        ← Real.toNNReal_pow c.scale_pos.le, ENNReal.ofReal]
    rw [himg] at hstep
    rw [ENNReal.ofReal_inv_of_pos (pow_pos c.scale_pos m), hstep, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos c.scale_pos m)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hpre_rb : c.sim ⁻¹' (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom) =
      reducedBoundary volume (⊤ : Opens _) c.pullback ∩ openCylinder c.radius c.height := by
    ext w
    simp only [mem_preimage, mem_inter_iff, c.mem_reducedBoundary_pullback_iff,
      c.mem_openDom_iff, c.simInv_sim]
  have hpush : μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom) =
      ENNReal.ofReal (c.scale ^ m) •
        Measure.map c.sim (μHE[m].restrict
          (reducedBoundary volume (⊤ : Opens _) c.pullback ∩ openCylinder c.radius c.height)) := by
    ext A hA
    rw [smul_apply, smul_eq_mul, Measure.map_apply hsim_meas hA,
      Measure.restrict_apply hA, Measure.restrict_apply (hsim_meas hA),
      ← hpre_rb, ← preimage_inter]
    have hmapA := congrArg (fun μ : Measure _ ↦
      μ (A ∩ (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom))) hsim_map
    rw [Measure.map_apply hsim_meas
      (hA.inter (measurableSet_reducedBoundary_measurability.inter c.isOpen_openDom.measurableSet)),
      smul_apply, smul_eq_mul,
      ENNReal.ofReal_inv_of_pos (pow_pos c.scale_pos m)] at hmapA
    rw [hmapA, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos c.scale_pos m)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hmap_comp :
      Measure.map c.sim (Measure.map (graphImmersion c.fn)
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y))) =
      Measure.map c.map
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) := by
    have hgi_aem := c.aemeasurable_graphImmersion_ball le_rfl
    have hmap_aem : AEMeasurable c.map
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) :=
      hsim_meas.comp_aemeasurable hgi_aem
    ext A hA
    rw [Measure.map_apply hsim_meas hA, Measure.map_apply_of_aemeasurable hgi_aem (hsim_meas hA),
      Measure.map_apply_of_aemeasurable hmap_aem hA]
    rfl
  have hsmul_wd :
      ENNReal.ofReal (c.scale ^ m) •
        ((volume.restrict (ball 0 c.radius)).withDensity
          fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) =
      (volume.restrict (ball 0 c.radius)).withDensity
        fun y ↦ ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul (pow_nonneg c.scale_pos.le m)]
  rw [hpush, hpb_full, hmap_comp]
  have hmap_aem1 : AEMeasurable c.map
      ((volume.restrict (ball 0 c.radius)).withDensity
        fun y ↦ ENNReal.ofReal (graphAreaElement c.fn y)) :=
    hsim_meas.comp_aemeasurable (c.aemeasurable_graphImmersion_ball le_rfl)
  have hmap_aem2 : AEMeasurable c.map
      ((volume.restrict (ball 0 c.radius)).withDensity
        fun y ↦ ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y)) := by
    rw [← hsmul_wd]; exact hmap_aem1.mono_ac (Measure.smul_absolutelyContinuous)
  ext A hA
  rw [smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hmap_aem1 hA,
    Measure.map_apply_of_aemeasurable hmap_aem2 hA, ← hsmul_wd, smul_apply, smul_eq_mul]

/-- Exact change-of-variables formula for integrals over `∂*s ∩ c.openDom`. -/
theorem setIntegral_openDom (c : SmoothMinimalChart s)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : AEStronglyMeasurable g
      (μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom))) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom, g z ∂μHE[m] =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c.radius,
        g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) := by
  have hmap_eq := c.restrict_reducedBoundary_openDom hs
  have hmap_aem : AEMeasurable c.map
      ((volume.restrict (ball 0 c.radius)).withDensity
        fun y ↦ ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y)) := by
    have hcont_on : ContinuousOn c.map (ball 0 c.radius) := by
      have heq : c.map = fun y ↦ c.simHomeo (graphSplitCLE m (y, c.fn y)) :=
        funext fun y ↦ by rw [map, graphSplitCLE_eq_graphImmersion]; rfl
      rw [heq]
      exact c.simHomeo.continuous.comp_continuousOn
        ((graphSplitCLE m).continuous.comp_continuousOn
          (continuousOn_id.prodMk c.contDiff.continuousOn))
    exact (hcont_on.aemeasurable measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [hmap_eq] at hg ⊢
  rw [integral_map hmap_aem hg]
  have hdens_meas : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y)) := by
    have hgrad_meas : Measurable (fun y ↦ ‖∇ c.fn y‖ ^ 2) := by
      have heq : (fun y ↦ ‖∇ c.fn y‖ ^ 2) = fun y ↦ ‖fderiv ℝ c.fn y‖ ^ 2 := by
        ext y; simp [gradient]
      rw [heq]
      exact ((measurable_fderiv ℝ c.fn).norm).pow_const 2
    have heq : (fun y ↦ ENNReal.ofReal (c.scale ^ m * graphAreaElement c.fn y)) =
        fun y ↦ ENNReal.ofReal (c.scale ^ m * √(1 + ‖∇ c.fn y‖ ^ 2)) :=
      funext fun y ↦ by rw [graphAreaElement_apply]
    rw [heq]
    exact (measurable_const.mul ((measurable_const.add hgrad_meas).sqrt)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg c.scale_pos.le m)
    (graphAreaElement_pos c.fn y).le), smul_eq_mul, mul_comm]

end SmoothMinimalChart

/-- Construct a centered `SmoothMinimalChart` at any point of a global perimeter minimizer with a
half-space tangent cone. -/
theorem exists_smoothMinimalChart_of_halfSpace_tangentCone (hm : 1 ≤ m)
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hx₀ : x₀ ∈ perimeterSupport (⊤ : Opens _) s) (hν₀ : ‖ν₀‖ = 1)
    {rseq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rseq k) (hr_lim : Tendsto rseq atTop (𝓝 0))
    (hconv : ∀ R > 0, Tendsto (fun k ↦ volume
        ((((rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s)) ∆ {z | ⟪z, ν₀⟫ < 0}) ∩ ball 0 R))
      atTop (𝓝 0)) :
    ∃ c : SmoothMinimalChart s,
      c.base = x₀ ∧ c.rot (eLast m) = ν₀ ∧ c.fn 0 = 0 ∧ ∇ c.fn 0 = 0 := by
  obtain ⟨r, hr, Q, hQ, u, hu0, hgrad0, _, hu_bd, hu_cd4, _, hH_zero, hsupp, hae⟩ :=
    exists_contDiff_four_minimal_graph_of_halfSpace_tangentCone hm hs hx₀ hν₀ hr_pos hr_lim hconv
  have hsupp' :
      perimeterSupport (⊤ : Opens _) (Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))) ∩
        openCylinder (1 / 8) (1 / 2) = graphImmersion u '' ball 0 (1 / 8) := by
    rw [hsupp]
    ext z; simp
  refine ⟨⟨x₀, r, hr, Q, u, 1 / 8, by norm_num, 1 / 2, by norm_num, hu_cd4,
    fun y _ ↦ (hu_bd y).trans_lt (by norm_num), hH_zero, hsupp', hae⟩, rfl, hQ, hu0, hgrad0⟩

end SmoothChart

end TauCeti
