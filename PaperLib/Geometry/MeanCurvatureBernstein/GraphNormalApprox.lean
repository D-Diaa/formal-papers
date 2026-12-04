module

public import PaperLib.Geometry.MeanCurvatureBernstein.FlatteningMap
import PaperLib.Geometry.MeanCurvatureBernstein.HeightBound
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Graph Area Formula, Projection Lower Bound, and Normal Coincidence

Helper infrastructure for `LipschitzGraphApprox`:
1. **Lipschitz graph area & integration formulas** (`euclideanHausdorffMeasure_graphSplitCLE_image`,
   `integral_graphSplitCLE_image`) via `TauCeti.MeasureTheory.Function.AreaFormula.Graph` and
   Rademacher's theorem.
2. **Cylindrical projection lower bound** (`volume_subset_le_projected_perimeter`) via translated
   `projection_identity_cylinder`, Besicovitch covering, and outer regularity.
3. **Empty/full vertical cones & a.e. normal coincidence**
   (`ae_outerNormal_eq_graphNormal_of_slope`) via
   `empty_or_full_of_isConnected_disjoint_perimeterSupport`, moving-center Lebesgue density,
   and `tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter`.
4. **Stationary vertical test** (`integral_inner_gradient_outerNormal_eq_zero`) via
   `IsPerimeterMinimizerOn.isStationaryVarifoldOn_perimeterVarifold`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein
open PaperLib.Geometry.MeasureTheory

section SwapGraph

private lemma mem_openCylinder_iff {n : ℕ} {ρ H : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openCylinder ρ H ↔ ‖projInit n z‖ < ρ ∧ |z (Fin.last n)| < H := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff, mem_Ioo, abs_lt]

private lemma mem_openSlab_iff {n : ℕ} {ρ a b : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openSlab ρ a b ↔
      ‖projInit n z‖ < ρ ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openSlab_iff, mem_ball_zero_iff, mem_Ioo]

private lemma eLast_last (n : ℕ) : eLast n (Fin.last n) = 1 := by
  have h1 : ⟪eLast n, eLast n⟫ = eLast n (Fin.last n) := inner_eLast_right (eLast n)
  rw [real_inner_self_eq_norm_sq, norm_eLast, one_pow] at h1
  exact h1.symm

private lemma inner_gradient_eq_fderiv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x' v' : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient f x', v'⟫ = fderiv ℝ f x' v' := by
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- Linear isometry swapping `WithLp 2 (ℝ × ℝ^n)` with `ℝ^{n+1}` via `graphSplitCLE n`. -/
private noncomputable def swapGraphLIE (n : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := graphSplitCLE n (p.ofLp.2, p.ofLp.1)
  invFun z := WithLp.toLp 2 (z (Fin.last n), projInit n z)
  map_add' p q := by
    change graphSplitCLE n ((p.ofLp.2 + q.ofLp.2), (p.ofLp.1 + q.ofLp.1)) =
      graphSplitCLE n (p.ofLp.2, p.ofLp.1) + graphSplitCLE n (q.ofLp.2, q.ofLp.1)
    rw [← map_add]; rfl
  map_smul' c p := by
    change graphSplitCLE n (c • p.ofLp.2, c • p.ofLp.1) =
      c • graphSplitCLE n (p.ofLp.2, p.ofLp.1)
    rw [← map_smul]; rfl
  left_inv p := (WithLp.ext_iff 2).2 <|
    Prod.ext (graphSplitCLE_last p.ofLp.2 p.ofLp.1) (projInit_graphSplitCLE p.ofLp.2 p.ofLp.1)
  right_inv z := by
    change graphSplitCLE n (projInit n z, z (Fin.last n)) = z
    exact graphSplitCLE_projInit_last z
  norm_map' p := by
    change ‖graphSplitCLE n (p.ofLp.2, p.ofLp.1)‖ = ‖p‖
    have hsq : ‖graphSplitCLE n (p.ofLp.2, p.ofLp.1)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_projInit_add_last, projInit_graphSplitCLE, graphSplitCLE_last,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs, add_comm]
    nlinarith [norm_nonneg (graphSplitCLE n (p.ofLp.2, p.ofLp.1)), norm_nonneg p]

private lemma swapGraphLIE_normalGraphEmbedding {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    swapGraphLIE n (TauCeti.normalGraphEmbedding u x') = graphSplitCLE n (x', u x') := by
  change graphSplitCLE n ((TauCeti.normalGraphEmbedding u x').snd,
    (TauCeti.normalGraphEmbedding u x').fst) = graphSplitCLE n (x', u x')
  rw [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]

/-- Extract a measurable full-measure subset `A' ⊆ A` on which a Lipschitz map is everywhere
differentiable, with both `A \ A'` and its graph image null. -/
private lemma exists_diff_subset_of_lipschitz {n : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ∃ A' ⊆ A, MeasurableSet A' ∧ (∀ x' ∈ A', DifferentiableAt ℝ u x') ∧
      (A' : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] A ∧
      ((fun x' ↦ graphSplitCLE n (x', u x')) '' A' : Set _) =ᵐ[μHE[n]]
        (fun x' ↦ graphSplitCLE n (x', u x')) '' A := by
  have hnull : volume {x' : EuclideanSpace ℝ (Fin n) | ¬DifferentiableAt ℝ u x'} = 0 :=
    ae_iff.mp hu.ae_differentiableAt_of_real
  obtain ⟨N, hsubN, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hnull
  have hdiff_vol : volume (A \ (A \ N)) = 0 :=
    measure_mono_null (fun x' hx' ↦ by by_contra h; exact hx'.2 ⟨hx'.1, h⟩) hN_vol
  have hcomp : (fun x' ↦ graphSplitCLE n (x', u x')) =
      (swapGraphLIE n) ∘ TauCeti.normalGraphEmbedding u :=
    funext fun x' ↦ (swapGraphLIE_normalGraphEmbedding u x').symm
  refine ⟨A \ N, sdiff_subset, hA.diff hN_meas, fun x' hx' ↦
    by_contra fun hnd ↦ hx'.2 (hsubN hnd), ?_, ?_⟩
  · rw [ae_eq_set]
    exact ⟨measure_mono_null (sdiff_eq_empty.mpr sdiff_subset ▸ Subset.rfl) measure_empty,
      hdiff_vol⟩
  · have hdiff_surf : μHE[n] ((fun x' ↦ graphSplitCLE n (x', u x')) '' (A \ (A \ N))) = 0 := by
      rw [hcomp, image_comp, (swapGraphLIE n).isometry.euclideanHausdorffMeasure_image]
      have hz := hu.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff
        (s := A \ (A \ N))
      rw [finrank_euclideanSpace_fin] at hz
      exact hz.mpr hdiff_vol
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr (image_mono sdiff_subset) ▸ Subset.rfl)
      measure_empty, ?_⟩
    exact measure_mono_null (fun z hz ↦ by
      obtain ⟨x', hx'A, rfl⟩ := hz.1
      exact ⟨x', ⟨hx'A, fun hx'A' ↦ hz.2 ⟨x', hx'A', rfl⟩⟩, rfl⟩) hdiff_surf

/-- Surface area formula for the `graphSplitCLE` graph of a globally Lipschitz function. -/
theorem euclideanHausdorffMeasure_graphSplitCLE_image {n : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    μHE[n] ((fun x' ↦ graphSplitCLE n (x', u x')) '' A) =
      ∫⁻ x' in A, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2)) := by
  obtain ⟨A', _, hA'_meas, hdiff, hA_ae, hG_ae⟩ := exists_diff_subset_of_lipschitz hu hA
  have hcomp : (fun x' ↦ graphSplitCLE n (x', u x')) =
      (swapGraphLIE n) ∘ TauCeti.normalGraphEmbedding u :=
    funext fun x' ↦ (swapGraphLIE_normalGraphEmbedding u x').symm
  rw [← measure_congr hG_ae, hcomp, image_comp,
    (swapGraphLIE n).isometry.euclideanHausdorffMeasure_image]
  have harea :=
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      hA'_meas hdiff
  rw [finrank_euclideanSpace_fin] at harea
  rw [harea, setLIntegral_congr hA_ae]

/-- Bochner integration formula on the `graphSplitCLE` graph of a globally Lipschitz function. -/
theorem integral_graphSplitCLE_image {n : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ z in (fun x' ↦ graphSplitCLE n (x', u x')) '' A, g z ∂μHE[n] =
      ∫ x' in A, Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) * g (graphSplitCLE n (x', u x')) := by
  obtain ⟨A', _, hA'_meas, hdiff, hA_ae, hG_ae⟩ := exists_diff_subset_of_lipschitz hu hA
  have hmp : MeasurePreserving (swapGraphLIE n)
      (μHE[n] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
    refine ⟨(swapGraphLIE n).continuous.measurable, ?_⟩
    ext S hS
    rw [Measure.map_apply (swapGraphLIE n).continuous.measurable hS]
    have himg : (swapGraphLIE n) '' ((swapGraphLIE n) ⁻¹' S) = S :=
      image_preimage_eq S (swapGraphLIE n).surjective
    rw [← himg, (swapGraphLIE n).isometry.euclideanHausdorffMeasure_image, himg]
  have hemb : MeasurableEmbedding (swapGraphLIE n) :=
    (swapGraphLIE n).toHomeomorph.measurableEmbedding
  have hcomp : (fun x' ↦ graphSplitCLE n (x', u x')) =
      (swapGraphLIE n) ∘ TauCeti.normalGraphEmbedding u :=
    funext fun x' ↦ (swapGraphLIE_normalGraphEmbedding u x').symm
  have hchg : ∫ z in (fun x' ↦ graphSplitCLE n (x', u x')) '' A', g z ∂μHE[n] =
      ∫ y in TauCeti.normalGraphEmbedding u '' A', g (swapGraphLIE n y) ∂μHE[n] := by
    have h1 := hemb.setIntegral_map (μ := (μHE[n] : Measure _))
      (s := (fun x' ↦ graphSplitCLE n (x', u x')) '' A') (g := g)
    rw [hmp.map_eq] at h1
    have hpre : (swapGraphLIE n) ⁻¹' ((fun x' ↦ graphSplitCLE n (x', u x')) '' A') =
        TauCeti.normalGraphEmbedding u '' A' := by
      ext y
      simp only [mem_preimage, mem_image, hcomp, Function.comp_apply]
      exact ⟨fun ⟨x', hx', hxy⟩ ↦ ⟨x', hx', (swapGraphLIE n).injective hxy⟩,
        fun ⟨x', hx', hxy⟩ ↦ ⟨x', hx', by rw [hxy]⟩⟩
    rw [hpre] at h1
    exact h1
  rw [← setIntegral_congr_set hG_ae, hchg]
  have harea :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hA'_meas hdiff (fun y ↦ g (swapGraphLIE n y))
  rw [finrank_euclideanSpace_fin] at harea
  rw [harea]
  simpa only [smul_eq_mul, swapGraphLIE_normalGraphEmbedding] using setIntegral_congr_set hA_ae

end SwapGraph

section ProjectionLowerBound

/-- **Missing base measure bound via projection identity + Besicovitch + outer regularity**:
if `s` satisfies the cylindrical height and slab separation assumptions on
`openCylinder (1/2) (1/2)`, then for every measurable `S ⊆ ball 0 (1/2)`,
`volume S ≤ μHE[n] (∂*s ∩ openCylinder (1/2) (1/2) ∩ projInit n ⁻¹' S)`. -/
theorem volume_subset_le_projected_perimeter {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h < 1 / 2)
    (hheight : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |z (Fin.last n)| ≤ h)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) = 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ ball 0 (1 / 2)) :
    volume S ≤
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) ∩
        projInit n ⁻¹' S) := by
  set R_cyl : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)
  have hR_cyl_fin : μHE[n] R_cyl < (∞ : ℝ≥0∞) := by
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have h1 := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
      (isCompact_closedBall 0 1) (subset_univ _)
    rw [hfin] at h1
    have hsub : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ closedBall 0 1 :=
      (openCylinder_subset_ball zero_le_one (by norm_num)).trans ball_subset_closedBall
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hsub)) h1
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.map (projInit n) ((μHE[n] : Measure _).restrict R_cyl)
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply (projInit n).continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact hR_cyl_fin
  -- Step 1: Open balls inside `ball 0 (1/2)`.
  have hball_le (x₀' : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
      (hsub : ball x₀' ρ ⊆ ball 0 (1 / 2)) :
      volume (ball x₀' ρ) ≤ ν (ball x₀' ρ) := by
    set x₀ : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (x₀', 0)
    have hx₀_init : projInit n x₀ = x₀' := projInit_graphSplitCLE x₀' 0
    have hx₀_last : x₀ (Fin.last n) = 0 := graphSplitCLE_last x₀' 0
    set s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := (· + x₀) ⁻¹' s
    have hs' : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s' := by
      refine ⟨?_, fun K hK _ ↦ ?_⟩
      · have hmeas : NullMeasurableSet
            (s' ∩ ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _)) volume := by
          have hpre : s' ∩ ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _) =
              (· + x₀) ⁻¹' (s ∩ ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _)) := rfl
          rw [hpre]
          exact hs.nullMeasurableSet_inter.preimage
            (measurePreserving_add_right volume x₀).quasiMeasurePreserving
        exact locallyIntegrableOn_indicator_const
          ((MeasureTheory.nullMeasurableSet_restrict MeasurableSet.univ.nullMeasurableSet).mpr
            hmeas) 1
      · obtain ⟨U, hKU, hUfin⟩ := hs.exists_opens_totalVariationOn_ne_top
          (hK.image (continuous_add_const x₀)) (subset_univ _)
        let Uh : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
          ⟨(· + x₀) ⁻¹' (U : Set _), U.isOpen.preimage (continuous_add_const x₀)⟩
        refine ⟨Uh, fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
        rw [← perimeter_def, perimeter_preimage_add_right (Ω := U) (fun _ hx ↦ hx)
          (fun y hy ↦ by change y - x₀ + x₀ ∈ U; simpa using hy)]
        rwa [← perimeter_def] at hUfin
    have hadd_mem {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ‖projInit n z‖ < ρ) :
        ‖projInit n (z + x₀)‖ < 1 / 2 := by
      have h1 : projInit n (z + x₀) ∈ ball x₀' ρ := by
        rw [map_add, hx₀_init, mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact hz
      exact mem_ball_zero_iff.mp (hsub h1)
    have hadd_last (z : EuclideanSpace ℝ (Fin (n + 1))) :
        (z + x₀) (Fin.last n) = z (Fin.last n) := by
      change z (Fin.last n) + x₀ (Fin.last n) = z (Fin.last n)
      rw [hx₀_last, add_zero]
    have hheight' : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2),
        |z (Fin.last n)| ≤ h := by
      intro z ⟨hzR, hzC⟩
      rw [mem_openCylinder_iff] at hzC
      have hmem := mem_reducedBoundary_preimage_addRight (μ := volume) x₀
        (Ω := (⊤ : Opens _)) (s := s) (x := z)
      rw [show Opens.comap (ContinuousMap.addRight x₀) (⊤ : Opens _) = ⊤ from rfl] at hmem
      have hz_s : z + x₀ ∈ R_cyl :=
        ⟨hmem.mp hzR, mem_openCylinder_iff.mpr
          ⟨hadd_mem hzC.1, by rw [hadd_last]; exact hzC.2⟩⟩
      simpa only [hadd_last] using hheight (z + x₀) hz_s
    have hmp_vol : MeasurePreserving (· + x₀) volume volume :=
      measurePreserving_add_right volume x₀
    have hemb_add : MeasurableEmbedding (· + x₀ : EuclideanSpace ℝ (Fin (n + 1)) → _) :=
      (Homeomorph.addRight x₀).measurableEmbedding
    have hempty' : volume (s' ∩ openSlab (n := n) ρ h (1 / 2)) = 0 := by
      have hsub_pre : s' ∩ openSlab (n := n) ρ h (1 / 2) ⊆
          (· + x₀) ⁻¹' (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) := by
        intro z ⟨hzs, hzS⟩
        rw [mem_openSlab_iff] at hzS
        exact ⟨hzs, mem_openSlab_iff.mpr ⟨hadd_mem hzS.1, by rw [hadd_last]; exact hzS.2⟩⟩
      refine measure_mono_null hsub_pre ?_
      rw [hmp_vol.measure_preimage_emb hemb_add]
      exact hempty
    have hfull' : volume (openSlab (n := n) ρ (-(1 / 2)) (-h) \ s') = 0 := by
      have hsub_pre : openSlab (n := n) ρ (-(1 / 2)) (-h) \ s' ⊆
          (· + x₀) ⁻¹' (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) := by
        intro z ⟨hzS, hzs⟩
        rw [mem_openSlab_iff] at hzS
        exact ⟨mem_openSlab_iff.mpr ⟨hadd_mem hzS.1, by rw [hadd_last]; exact hzS.2⟩, hzs⟩
      refine measure_mono_null hsub_pre ?_
      rw [hmp_vol.measure_preimage_emb hemb_add]
      exact hfull
    have hproj := projection_identity_cylinder hs' hρ hh0 hh2 hheight' hempty' hfull'
    have hR'_meas : MeasurableSet
        (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) :=
      measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder _ _).measurableSet
    have himg_eq : (· + x₀) ''
        (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) =
        R_cyl ∩ projInit n ⁻¹' ball x₀' ρ := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzR, hzC⟩, rfl⟩
        rw [mem_openCylinder_iff] at hzC
        have hmem := mem_reducedBoundary_preimage_addRight (μ := volume) x₀
          (Ω := (⊤ : Opens _)) (s := s) (x := z)
        rw [show Opens.comap (ContinuousMap.addRight x₀) (⊤ : Opens _) = ⊤ from rfl] at hmem
        refine ⟨⟨hmem.mp hzR, mem_openCylinder_iff.mpr
          ⟨hadd_mem hzC.1, by rw [hadd_last]; exact hzC.2⟩⟩, ?_⟩
        rw [mem_preimage, map_add, hx₀_init, mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact hzC.1
      · rintro ⟨⟨hwR, hwC⟩, hwB⟩
        rw [mem_openCylinder_iff] at hwC
        rw [mem_preimage, mem_ball, dist_eq_norm] at hwB
        refine ⟨w - x₀, ⟨?_, ?_⟩, sub_add_cancel w x₀⟩
        · have hmem := mem_reducedBoundary_preimage_addRight (μ := volume) x₀
            (Ω := (⊤ : Opens _)) (s := s) (x := w - x₀)
          rw [show Opens.comap (ContinuousMap.addRight x₀) (⊤ : Opens _) = ⊤ from rfl,
            sub_add_cancel] at hmem
          exact hmem.mpr hwR
        · rw [mem_openCylinder_iff]
          refine ⟨by rw [map_sub, hx₀_init]; exact hwB, ?_⟩
          have hl : (w - x₀) (Fin.last n) = w (Fin.last n) := by
            change w (Fin.last n) - x₀ (Fin.last n) = w (Fin.last n); rw [hx₀_last, sub_zero]
          rw [hl]; exact hwC.2
    have hmeas_eq :
        μHE[n] (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) =
          ν (ball x₀' ρ) := by
      rw [← (isometry_add_right x₀).euclideanHausdorffMeasure_image, himg_eq,
        Measure.map_apply (projInit n).continuous.measurable measurableSet_ball,
        Measure.restrict_apply ((projInit n).continuous.measurable measurableSet_ball),
        inter_comm]
    have hfin' : μHE[n] (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) <
        (∞ : ℝ≥0∞) := by
      rw [hmeas_eq]; exact measure_lt_top ν _
    have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ))
        (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) μHE[n] :=
      integrableOn_const hfin'.ne
    have hint_nu : IntegrableOn
        (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) s' z, eLast n⟫)
        (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) μHE[n] := by
      have h1 := integrableOn_one_sub_inner_outerNormal s' (eLast n)
        (A := openCylinder ρ (1 / 2)) (isOpen_openCylinder _ _).measurableSet
        (by simpa only [finrank_euclideanSpace_fin, add_tsub_cancel_right] using hfin')
      have h2 : IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s' z, eLast n⟫)
          (reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2)) μHE[n] := by
        simpa only [finrank_euclideanSpace_fin, add_tsub_cancel_right] using h1
      have heq : (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) s' z, eLast n⟫) =
          (fun _ ↦ (1 : ℝ)) -
            (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s' z, eLast n⟫) := by
        ext z; simp
      rw [heq]
      exact hint1.sub h2
    have hle_real : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) ≤
        (ν (ball x₀' ρ)).toReal := by
      calc volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
          = ∫ z in reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2),
              ⟪outerNormal volume (⊤ : Opens _) s' z, eLast n⟫ ∂μHE[n] := hproj.symm
        _ ≤ ∫ _ in reducedBoundary volume (⊤ : Opens _) s' ∩ openCylinder ρ (1 / 2),
              (1 : ℝ) ∂μHE[n] := by
            refine setIntegral_mono_on hint_nu hint1 hR'_meas fun z hz ↦ ?_
            have := one_sub_inner_outerNormal_nonneg hz.1 (norm_eLast n)
            linarith
        _ = (μHE[n] (reducedBoundary volume (⊤ : Opens _) s' ∩
              openCylinder ρ (1 / 2))).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
        _ = (ν (ball x₀' ρ)).toReal := by rw [hmeas_eq]
    have hvol_eq : volume (ball x₀' ρ) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
      rw [Measure.addHaar_ball_of_pos volume x₀' hρ, Measure.addHaar_ball_of_pos volume 0 hρ]
    rw [hvol_eq, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_toReal (measure_lt_top ν _).ne]
    exact ENNReal.ofReal_le_ofReal hle_real
  -- Step 2: Closed balls inside `ball 0 (1/2)`.
  have hclosedBall_le (x₀' : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
      (hsub : closedBall x₀' ρ ⊆ ball 0 (1 / 2)) :
      volume (closedBall x₀' ρ) ≤ ν (closedBall x₀' ρ) := by
    rw [measure_congr (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero x₀' ρ hρ.ne')]
    exact (hball_le x₀' hρ (ball_subset_closedBall.trans hsub)).trans
      (measure_mono ball_subset_closedBall)
  -- Step 3: Every open `U ⊆ ball 0 (1/2)` satisfies `volume U ≤ ν U` via Besicovitch covering.
  have hopen_le {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
      (hU_sub : U ⊆ ball 0 (1 / 2)) :
      volume U ≤ ν U := by
    let f : EuclideanSpace ℝ (Fin n) → Set ℝ :=
      fun x' ↦ {r : ℝ | 0 < r ∧ closedBall x' r ⊆ U}
    have hf : ∀ x' ∈ U, ∀ δ > 0, (f x' ∩ Ioo 0 δ).Nonempty := by
      intro x' hx' δ hδ
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x' hx'
      refine ⟨min (ε / 2) (δ / 2), ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩⟩
      · exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hball
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨t, r, ht_count, _, hr_mem, hcov, hdisj⟩ :=
      Besicovitch.exists_disjoint_closedBall_covering_ae volume f U hf (fun _ ↦ 1)
        (fun _ _ ↦ one_pos)
    have ht_meas : ∀ x' ∈ t, MeasurableSet (closedBall x' (r x')) := fun _ _ ↦
      isClosed_closedBall.measurableSet
    have hunion_sub : (⋃ x' ∈ t, closedBall x' (r x')) ⊆ U :=
      iUnion₂_subset fun x' hx' ↦ (hr_mem x' hx').1.2
    have hsub_u : U ⊆ (⋃ x' ∈ t, closedBall x' (r x')) ∪
        (U \ ⋃ x' ∈ t, closedBall x' (r x')) :=
      fun x hx ↦ by
        by_cases h : x ∈ ⋃ x' ∈ t, closedBall x' (r x')
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    calc volume U
        ≤ volume (⋃ x' ∈ t, closedBall x' (r x')) := by
          calc volume U
              ≤ volume ((⋃ x' ∈ t, closedBall x' (r x')) ∪
                  (U \ ⋃ x' ∈ t, closedBall x' (r x'))) := measure_mono hsub_u
            _ ≤ volume (⋃ x' ∈ t, closedBall x' (r x')) +
                  volume (U \ ⋃ x' ∈ t, closedBall x' (r x')) := measure_union_le _ _
            _ = volume (⋃ x' ∈ t, closedBall x' (r x')) := by rw [hcov, add_zero]
      _ = ∑' x' : t, volume (closedBall x'.1 (r x'.1)) := measure_biUnion ht_count hdisj ht_meas
      _ ≤ ∑' x' : t, ν (closedBall x'.1 (r x'.1)) :=
          tsum_le_tsum fun x' ↦
            hclosedBall_le x'.1 (hr_mem x'.1 x'.2).1.1 ((hr_mem x'.1 x'.2).1.2.trans hU_sub)
      _ = ν (⋃ x' ∈ t, closedBall x' (r x')) := (measure_biUnion ht_count hdisj ht_meas).symm
      _ ≤ ν U := measure_mono hunion_sub
  -- Step 4: Outer regularity of finite Borel measure `ν` extends the bound to measurable `S`.
  have hν_le : volume S ≤ ν S := by
    rw [S.measure_eq_iInf_isOpen ν]
    refine le_iInf fun U ↦ le_iInf fun hSU ↦ le_iInf fun hU_open ↦ ?_
    have hU' : IsOpen (U ∩ ball 0 (1 / 2)) := hU_open.inter isOpen_ball
    calc volume S
        ≤ volume (U ∩ ball 0 (1 / 2)) := measure_mono (subset_inter hSU hS_sub)
      _ ≤ ν (U ∩ ball 0 (1 / 2)) := hopen_le hU' inter_subset_right
      _ ≤ ν U := measure_mono inter_subset_left
  refine hν_le.trans_eq ?_
  rw [Measure.map_apply (projInit n).continuous.measurable hS_meas,
    Measure.restrict_apply ((projInit n).continuous.measurable hS_meas), inter_comm]

end ProjectionLowerBound

section ConeAndNormalCoincidence

/-- Signed open vertical cone of slope `1/3` above (`σ = 1`) or below (`σ = -1`) `y` inside
`openCylinder (1/2) (1/2)`. -/
private def signedCone {n : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {p ∈ openCylinder (1 / 2) (1 / 2) |
    (1 / 3 : ℝ) * ‖projInit n p - projInit n y‖ < σ * (p (Fin.last n) - y (Fin.last n))}

private lemma isOpen_signedCone {n : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    IsOpen (signedCone σ y) :=
  (isOpen_openCylinder _ _).inter <| isOpen_lt
    (continuous_const.mul ((projInit n).continuous.sub continuous_const).norm)
    (continuous_const.mul ((EuclideanSpace.proj (Fin.last n)).continuous.sub continuous_const))

private lemma convex_signedCone {n : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Convex ℝ (signedCone σ y) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_openCylinder (1 / 2) (1 / 2) hp.1 hq.1 ha hb hab, ?_⟩
  have hlin : projInit n (a • p + b • q) - projInit n y =
      a • (projInit n p - projInit n y) + b • (projInit n q - projInit n y) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab,
      one_smul]
  have hnorm : ‖projInit n (a • p + b • q) - projInit n y‖ ≤
      a * ‖projInit n p - projInit n y‖ + b * ‖projInit n q - projInit n y‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hlast : σ * ((a • p + b • q) (Fin.last n) - y (Fin.last n)) =
      a * (σ * (p (Fin.last n) - y (Fin.last n))) +
        b * (σ * (q (Fin.last n) - y (Fin.last n))) := by
    change σ * (a * p (Fin.last n) + b * q (Fin.last n) - y (Fin.last n)) = _
    have hcomb : a * p (Fin.last n) + b * q (Fin.last n) - y (Fin.last n) =
        a * (p (Fin.last n) - y (Fin.last n)) + b * (q (Fin.last n) - y (Fin.last n)) := by
      calc a * p (Fin.last n) + b * q (Fin.last n) - y (Fin.last n)
          = a * p (Fin.last n) + b * q (Fin.last n) - (a + b) * y (Fin.last n) := by
              rw [hab, one_mul]
        _ = a * (p (Fin.last n) - y (Fin.last n)) + b * (q (Fin.last n) - y (Fin.last n)) := by
              ring
    rw [hcomb]; ring
  rw [hlast]
  have hstrict : a * ((1 / 3 : ℝ) * ‖projInit n p - projInit n y‖) +
      b * ((1 / 3 : ℝ) * ‖projInit n q - projInit n y‖) <
      a * (σ * (p (Fin.last n) - y (Fin.last n))) +
        b * (σ * (q (Fin.last n) - y (Fin.last n))) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp only [zero_mul, zero_add, one_mul]; exact hq.2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
        (mul_le_mul_of_nonneg_left hq.2.le hb)
  linarith

/-- If every point of `perimeterSupport ⊤ s ∩ openCylinder (1/2) (1/2)` stays within slope `1/3`
of `y`, then `s` is a.e. empty on `signedCone 1 y` and a.e. full on `signedCone (-1) y`. -/
private lemma empty_full_cones_of_slope {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {h : ℝ} (hh : h ≤ 1 / 48)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) = 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy_cyl : y ∈ openCylinder (1 / 2) (1 / 2)) (hy_h : |y (Fin.last n)| ≤ 1 / 48)
    (hslope : ∀ w ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |w (Fin.last n) - y (Fin.last n)| ≤ (1 / 3 : ℝ) * ‖projInit n w - projInit n y‖) :
    volume (s ∩ signedCone 1 y) = 0 ∧ volume (signedCone (-1) y \ s) = 0 := by
  have hy_init : ‖projInit n y‖ < 1 / 2 := (mem_openCylinder_iff.mp hy_cyl).1
  have hy_abs : -(1 / 48 : ℝ) ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ 1 / 48 := abs_le.mp hy_h
  have hdisj_signed (σ : ℝ) (hσ : |σ| = 1) :
      Disjoint (signedCone σ y) (perimeterSupport (⊤ : Opens _) s) :=
    disjoint_left.mpr fun w hw hws ↦ by
      have hle := hslope w ⟨hws, hw.1⟩
      have h1 : σ * (w (Fin.last n) - y (Fin.last n)) ≤ |w (Fin.last n) - y (Fin.last n)| := by
        have h2 := le_abs_self (σ * (w (Fin.last n) - y (Fin.last n)))
        rwa [abs_mul, hσ, one_mul] at h2
      linarith [hw.2]
  constructor
  · set ppos : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (projInit n y, 1 / 4)
    have hp_cone : ppos ∈ signedCone 1 y := by
      refine ⟨mem_openCylinder_iff.mpr ?_, ?_⟩
      · rw [projInit_graphSplitCLE, graphSplitCLE_last]; exact ⟨hy_init, by norm_num⟩
      · rw [projInit_graphSplitCLE, graphSplitCLE_last, sub_self, norm_zero, mul_zero, one_mul]
        linarith [hy_abs.2]
    have hp_slab : ppos ∈ openSlab (n := n) (1 / 2) h (1 / 2) := by
      rw [mem_openSlab_iff, projInit_graphSplitCLE, graphSplitCLE_last]
      exact ⟨hy_init, by linarith, by norm_num⟩
    have hconn : IsConnected (signedCone 1 y) :=
      ⟨⟨ppos, hp_cone⟩, (convex_signedCone 1 y).isPreconnected⟩
    rcases empty_or_full_of_isConnected_disjoint_perimeterSupport
        (U := ⟨signedCone 1 y, isOpen_signedCone 1 y⟩) hconn
        (hdisj_signed 1 (by norm_num)) with h0 | h1
    · exact h0
    · exfalso
      change volume (signedCone 1 y \ s) = 0 at h1
      set W := signedCone 1 y ∩ openSlab (n := n) (1 / 2) h (1 / 2)
      have hW_pos : 0 < volume W :=
        ((isOpen_signedCone 1 y).inter (isOpen_openSlab _ _ _)).measure_pos volume
          ⟨ppos, hp_cone, hp_slab⟩
      have hW_zero : volume W = 0 := by
        have hsub : W ⊆ (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) ∪ (signedCone 1 y \ s) :=
          fun q hq ↦ by
            by_cases hqs : q ∈ s
            · exact Or.inl ⟨hqs, hq.2⟩
            · exact Or.inr ⟨hq.1, hqs⟩
        refine le_antisymm ?_ bot_le
        calc volume W
            ≤ volume ((s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) ∪ (signedCone 1 y \ s)) :=
              measure_mono hsub
          _ ≤ volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) + volume (signedCone 1 y \ s) :=
              measure_union_le _ _
          _ = 0 := by rw [hempty, h1, add_zero]
      exact hW_pos.ne' hW_zero
  · set pneg : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (projInit n y, -(1 / 4))
    have hp_cone : pneg ∈ signedCone (-1) y := by
      refine ⟨mem_openCylinder_iff.mpr ?_, ?_⟩
      · rw [projInit_graphSplitCLE, graphSplitCLE_last]; exact ⟨hy_init, by norm_num⟩
      · rw [projInit_graphSplitCLE, graphSplitCLE_last, sub_self, norm_zero, mul_zero]
        linarith [hy_abs.1]
    have hp_slab : pneg ∈ openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) := by
      rw [mem_openSlab_iff, projInit_graphSplitCLE, graphSplitCLE_last]
      exact ⟨hy_init, by norm_num, by linarith⟩
    have hconn : IsConnected (signedCone (-1) y) :=
      ⟨⟨pneg, hp_cone⟩, (convex_signedCone (-1) y).isPreconnected⟩
    rcases empty_or_full_of_isConnected_disjoint_perimeterSupport
        (U := ⟨signedCone (-1) y, isOpen_signedCone (-1) y⟩) hconn
        (hdisj_signed (-1) (by norm_num)) with h0 | h1
    · exfalso
      change volume (s ∩ signedCone (-1) y) = 0 at h0
      set W := signedCone (-1) y ∩ openSlab (n := n) (1 / 2) (-(1 / 2)) (-h)
      have hW_pos : 0 < volume W :=
        ((isOpen_signedCone (-1) y).inter (isOpen_openSlab _ _ _)).measure_pos volume
          ⟨pneg, hp_cone, hp_slab⟩
      have hW_zero : volume W = 0 := by
        have hsub : W ⊆ (s ∩ signedCone (-1) y) ∪
            (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) :=
          fun q hq ↦ by
            by_cases hqs : q ∈ s
            · exact Or.inl ⟨hqs, hq.1⟩
            · exact Or.inr ⟨hq.2, hqs⟩
        refine le_antisymm ?_ bot_le
        calc volume W
            ≤ volume ((s ∩ signedCone (-1) y) ∪
                (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s)) := measure_mono hsub
          _ ≤ volume (s ∩ signedCone (-1) y) +
                volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) := measure_union_le _ _
          _ = 0 := by rw [h0, hfull, add_zero]
      exact hW_pos.ne' hW_zero
    · exact h1

/-- Common moving-center cone inclusion: if `σ ∈ {1, -1}` and `σ * (t - fderiv u x' v') > 0`,
then for small `r > 0` there is `y' ∈ A` whose `signedCone σ` contains `z + r • ball v δ`. -/
private lemma eventually_exists_signedCone_ball {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {x' : EuclideanSpace ℝ (Fin n)} (hx'_ball : x' ∈ ball 0 (1 / 2)) (hu_bd : |u x'| < 1 / 2)
    (hx'_diff : DifferentiableAt ℝ u x')
    (hx'_dens : ∀ K : ℕ, ∀ (w : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ r in 𝓝[>] 0, x' ∈ closedBall (w r) ((K : ℝ) * δ r)) →
      Tendsto (fun r ↦ volume (A ∩ closedBall (w r) (δ r)) / volume (closedBall (w r) (δ r)))
        (𝓝[>] 0) (𝓝 1))
    {σ : ℝ} (hσ : |σ| = 1) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hd : 0 < σ * (v (Fin.last n) - fderiv ℝ u x' (projInit n v))) :
    ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ y' ∈ A,
      ball v δ ⊆ (fun q ↦ graphSplitCLE n (x', u x') + r • q) ⁻¹'
        signedCone σ (graphSplitCLE n (y', u y')) := by
  set z : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (x', u x')
  set v' := projInit n v
  set t := v (Fin.last n)
  set d : ℝ := σ * (t - fderiv ℝ u x' v')
  set δ : ℝ := min (d / 8) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le : δ ≤ d / 8 := min_le_left _ _
  refine ⟨δ, hδ_pos, ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (‖v'‖ / δ + 1)
  have hδ_tend : Tendsto (fun r : ℝ ↦ δ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ δ * r) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using
        (tendsto_const_nhds (x := δ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hδ_pos hr
  have hmem_K : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      x' ∈ closedBall (x' + r • v') ((K : ℝ) * (δ * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le]
    have h1 : ‖v'‖ ≤ (K : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (by linarith)
    nlinarith
  have hdens := hx'_dens K (fun r ↦ x' + r • v') (fun r ↦ δ * r) hδ_tend hmem_K
  have hev_nonempty : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (A ∩ closedBall (x' + r • v') (δ * r)).Nonempty := by
    filter_upwards [hdens.eventually (Ioi_mem_nhds (show (0 : ℝ≥0∞) < 1 from one_pos))]
      with r hr
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty, ENNReal.zero_div] at hr
    exact lt_irrefl 0 hr
  set ε : ℝ := d / (4 * (‖v'‖ + δ + 1))
  have hε_pos : 0 < ε := by positivity
  have hlittle := hx'_diff.hasFDerivAt.isLittleO.bound hε_pos
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨ρ₁, hρ₁, hρ₁_bd⟩ := hlittle
  have hz_cyl : z ∈ openCylinder (1 / 2) (1 / 2) := by
    rw [mem_openCylinder_iff]
    exact ⟨by simpa [z] using mem_ball_zero_iff.mp hx'_ball, by simpa [z] using hu_bd⟩
  obtain ⟨ρ₂, hρ₂, hρ₂_cyl⟩ :=
    Metric.isOpen_iff.mp (isOpen_openCylinder (1 / 2) (1 / 2)) z hz_cyl
  set R0 : ℝ := min (ρ₁ / (‖v'‖ + δ + 1)) (ρ₂ / (‖v‖ + δ + 1))
  have hR0_pos : 0 < R0 := lt_min (by positivity) (by positivity)
  have hev_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R0 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hR0_pos)
  filter_upwards [self_mem_nhdsWithin, hev_nonempty, hev_small]
    with r (hr : 0 < r) ⟨y', hy'A, hy'B⟩ hrR0
  refine ⟨y', hy'A, fun q hq ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hq
  have hy'_dist : ‖y' - (x' + r • v')‖ ≤ δ * r := by
    simpa only [mem_closedBall, dist_eq_norm] using hy'B
  have hy'_sub_x' : ‖y' - x'‖ ≤ (‖v'‖ + δ) * r := by
    have h1 : y' - x' = (y' - (x' + r • v')) + r • v' := by abel
    rw [h1]
    calc ‖(y' - (x' + r • v')) + r • v'‖
        ≤ ‖y' - (x' + r • v')‖ + ‖r • v'‖ := norm_add_le _ _
      _ ≤ δ * r + r * ‖v'‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]; linarith
      _ = (‖v'‖ + δ) * r := by ring
  have hy'_near : dist y' x' < ρ₁ := by
    rw [dist_eq_norm]
    have h1 : r < ρ₁ / (‖v'‖ + δ + 1) := hrR0.trans_le (min_le_left _ _)
    have h2 : (‖v'‖ + δ + 1) * r < ρ₁ := by
      have := (lt_div_iff₀ (show (0 : ℝ) < ‖v'‖ + δ + 1 by positivity)).mp h1; linarith
    nlinarith [norm_nonneg v']
  have hu_err : |u y' - u x' - fderiv ℝ u x' (y' - x')| ≤ (d / 4) * r := by
    have h1 := hρ₁_bd hy'_near
    rw [Real.norm_eq_abs] at h1
    have h2 : ε * ‖y' - x'‖ ≤ (d / 4) * r := by
      calc ε * ‖y' - x'‖
          ≤ ε * ((‖v'‖ + δ) * r) := mul_le_mul_of_nonneg_left hy'_sub_x' hε_pos.le
        _ ≤ ε * ((‖v'‖ + δ + 1) * r) := by nlinarith
        _ = (d / 4) * r := by
            dsimp only [ε]; field_simp [show (‖v'‖ + δ + 1 : ℝ) ≠ 0 by positivity]
    exact h1.trans h2
  have hfd_lip : |fderiv ℝ u x' (y' - (x' + r • v'))| ≤ (1 / 3 : ℝ) * (δ * r) := by
    have h1 := (fderiv ℝ u x').le_opNorm (y' - (x' + r • v'))
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖fderiv ℝ u x'‖ ≤ 1 / 3 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hu_lip (x₀ := x')
    exact h1.trans (mul_le_mul h2 hy'_dist (norm_nonneg _) (by norm_num))
  have hq_norm : ‖q‖ < ‖v‖ + δ := by
    have h1 : q = (q - v) + v := by abel
    rw [h1]; linarith [norm_add_le (q - v) v]
  have hp_cyl : z + r • q ∈ openCylinder (1 / 2) (1 / 2) := by
    apply hρ₂_cyl
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 : r < ρ₂ / (‖v‖ + δ + 1) := hrR0.trans_le (min_le_right _ _)
    have h2 : r * (‖v‖ + δ + 1) < ρ₂ :=
      (lt_div_iff₀ (show (0 : ℝ) < ‖v‖ + δ + 1 by positivity)).mp h1
    nlinarith
  refine ⟨hp_cyl, ?_⟩
  have hproj_p : projInit n (z + r • q) - projInit n (graphSplitCLE n (y', u y')) =
      r • (projInit n q - v') - (y' - (x' + r • v')) := by
    rw [map_add, map_smul, projInit_graphSplitCLE, projInit_graphSplitCLE, smul_sub]; abel
  have hproj_bd : ‖projInit n (z + r • q) - projInit n (graphSplitCLE n (y', u y'))‖ ≤
      2 * δ * r := by
    rw [hproj_p]
    have h1 : ‖projInit n q - v'‖ ≤ δ := by
      rw [← map_sub]; exact (norm_projInit_le (q - v)).trans hq.le
    calc ‖r • (projInit n q - v') - (y' - (x' + r • v'))‖
        ≤ ‖r • (projInit n q - v')‖ + ‖y' - (x' + r • v')‖ := norm_sub_le _ _
      _ ≤ r * δ + δ * r := by rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
      _ = 2 * δ * r := by ring
  have hq_err : |q (Fin.last n) - t| ≤ δ := by
    have hsq := norm_sq_eq_projInit_add_last (q - v)
    have h2 : ((q - v) (Fin.last n)) ^ 2 ≤ ‖q - v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖projInit n (q - v)‖]
    rw [← sq_abs] at h2
    have h3 : |(q - v) (Fin.last n)| ≤ ‖q - v‖ := by
      nlinarith [abs_nonneg ((q - v) (Fin.last n)), norm_nonneg (q - v)]
    exact h3.trans hq.le
  have hfd_split : fderiv ℝ u x' (y' - x') =
      r * fderiv ℝ u x' v' + fderiv ℝ u x' (y' - (x' + r • v')) := by
    have h1 : y' - x' = r • v' + (y' - (x' + r • v')) := by abel
    rw [h1, map_add, map_smul, smul_eq_mul]
  have hrem_bd : |((z + r • q) (Fin.last n) - (graphSplitCLE n (y', u y')) (Fin.last n)) -
      r * (t - fderiv ℝ u x' v')| ≤ (4 / 3) * δ * r + (d / 4) * r := by
    have hlast_eq : (z + r • q) (Fin.last n) - (graphSplitCLE n (y', u y')) (Fin.last n) -
        r * (t - fderiv ℝ u x' v') =
        r * (q (Fin.last n) - t) - (u y' - u x' - fderiv ℝ u x' (y' - x')) -
          fderiv ℝ u x' (y' - (x' + r • v')) := by
      have hz1 : (z + r • q) (Fin.last n) = u x' + r * q (Fin.last n) := by
        change z (Fin.last n) + r * q (Fin.last n) = _; rw [graphSplitCLE_last]
      rw [hz1, graphSplitCLE_last, hfd_split]; ring
    rw [hlast_eq]
    have h1 : |r * (q (Fin.last n) - t)| ≤ δ * r := by
      rw [abs_mul, abs_of_pos hr]; nlinarith
    have htri : |r * (q (Fin.last n) - t) - (u y' - u x' - fderiv ℝ u x' (y' - x')) -
        fderiv ℝ u x' (y' - (x' + r • v'))| ≤
        |r * (q (Fin.last n) - t)| + |u y' - u x' - fderiv ℝ u x' (y' - x')| +
          |fderiv ℝ u x' (y' - (x' + r • v'))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  have hσ_rem : |σ * ((z + r • q) (Fin.last n) - (graphSplitCLE n (y', u y')) (Fin.last n)) -
      r * d| ≤ (4 / 3) * δ * r + (d / 4) * r := by
    have heq :
        σ * ((z + r • q) (Fin.last n) - (graphSplitCLE n (y', u y')) (Fin.last n)) - r * d =
        σ * (((z + r • q) (Fin.last n) - (graphSplitCLE n (y', u y')) (Fin.last n)) -
          r * (t - fderiv ℝ u x' v')) := by dsimp only [d]; ring
    rw [heq, abs_mul, hσ, one_mul]
    exact hrem_bd
  have hlow := (abs_le.mp hσ_rem).1
  nlinarith

/-- **A.e. normal coincidence on the Lipschitz graph**: given a measurable subset
`A ⊆ ball 0 (1/2)` whose graph under a `(1/3)`-Lipschitz function `u` with `|u| ≤ h ≤ 1/48` lies
in `∂*s ∩ openCylinder (1/2) (1/2)` and satisfies the `(1/3)` slope bound against
`perimeterSupport`, for a.e. `x' ∈ A` the outer normal
`outerNormal volume ⊤ s (graphSplitCLE n (x', u x'))` coincides with
`(-∇u(x'), 1) / √(1 + ‖∇u(x')‖²)`. -/
theorem ae_outerNormal_eq_graphNormal_of_slope {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {h : ℝ} (hh : h ≤ 1 / 48)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    (hu_bd : ∀ x', |u x'| ≤ h)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (hA_rb : ∀ y' ∈ A, graphSplitCLE n (y', u y') ∈
      reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2))
    (hslope : ∀ y' ∈ A,
      ∀ w ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
        |w (Fin.last n) - u y'| ≤ (1 / 3 : ℝ) * ‖projInit n w - y'‖) :
    ∀ᵐ x' ∂volume.restrict A,
      let g := gradient u x'
      let ν := outerNormal volume (⊤ : Opens _) s (graphSplitCLE n (x', u x'))
      ν (Fin.last n) = (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ ∧
        projInit n ν = -((Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ • g) := by
  have hG_cones : ∀ y' ∈ A,
      volume (s ∩ signedCone 1 (graphSplitCLE n (y', u y'))) = 0 ∧
        volume (signedCone (-1) (graphSplitCLE n (y', u y')) \ s) = 0 := by
    intro y' hy'
    refine empty_full_cones_of_slope hh hempty hfull (hA_rb y' hy').2
      (by simpa [graphSplitCLE_last] using (hu_bd y').trans hh) fun w hw ↦ ?_
    simpa only [graphSplitCLE_last, projInit_graphSplitCLE] using hslope y' hy' w hw
  have hdens_all : ∀ᵐ x' ∂volume.restrict A, ∀ K : ℕ,
      ∀ (w : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ),
        Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
        (∀ᶠ r in 𝓝[>] 0, x' ∈ closedBall (w r) ((K : ℝ) * δ r)) →
        Tendsto (fun r ↦ volume (A ∩ closedBall (w r) (δ r)) /
            volume (closedBall (w r) (δ r)))
          (𝓝[>] 0) (𝓝 1) := by
    rw [ae_all_iff]
    intro K
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) A (K : ℝ)]
      with x' hx' w δ hδ hmem
    exact hx' w δ hδ hmem
  have hdiff_A : ∀ᵐ x' ∂volume.restrict A, DifferentiableAt ℝ u x' :=
    ae_restrict_of_ae hu_lip.ae_differentiableAt_of_real
  filter_upwards [ae_restrict_mem hA_meas, hdiff_A, hdens_all] with x' hx'A hx'_diff hx'_dens
  set z : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (x', u x')
  set g := gradient u x'
  set ν := outerNormal volume (⊤ : Opens _) s z
  have hz_rb : z ∈ reducedBoundary volume (⊤ : Opens _) s := (hA_rb x' hx'A).1
  have hu_lt : |u x'| < 1 / 2 := (hu_bd x').trans_lt (hh.trans_lt (by norm_num))
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  -- Unified half-space exclusion via blow-up for `σ = 1` and `σ = -1`.
  have hhalf (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (v : EuclideanSpace ℝ (Fin (n + 1)))
      (hv : 0 < σ * (v (Fin.last n) - fderiv ℝ u x' (projInit n v))) :
      0 ≤ σ * ⟪v, ν⟫ := by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨δ, hδ_pos, hev⟩ := eventually_exists_signedCone_ball hu_lip (hA_sub hx'A) hu_lt
      hx'_diff hx'_dens hσ_abs hv
    have hblow := tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (Ω := (⊤ : Opens _)) hdim hz_rb (isCompact_closedBall v δ)
    have hscale_null (r : ℝ) (hr : 0 < r) {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        (hT : volume T = 0) : volume ((fun q ↦ z + r • q) ⁻¹' T) = 0 := by
      have hcomp : (fun q ↦ z + r • q) = (· + z) ∘ (r • ·) := by ext q; simp [add_comm]
      rw [hcomp, preimage_comp, Measure.addHaar_preimage_smul volume hr.ne',
        (measurePreserving_add_right volume z).measure_preimage_emb
          (Homeomorph.addRight z).measurableEmbedding, hT, mul_zero]
    let D : ℝ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      fun r ↦ (((fun q ↦ z + r • q) ⁻¹' s) ∆ {q | ⟪q, ν⟫ < 0}) ∩ closedBall v δ
    have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        volume ({q | σ * ⟪q, ν⟫ < 0} ∩ ball v δ) ≤ volume (D r) := by
      filter_upwards [self_mem_nhdsWithin, hev] with r (hr : 0 < r) ⟨y', hy'A, hsub_ball⟩
      rcases hσ with rfl | rfl
      · have hr0 : volume (((fun q ↦ z + r • q) ⁻¹' s) ∩ ball v δ) = 0 :=
          measure_mono_null (fun q hq ↦ show q ∈ _ ∧ q ∈ _ from ⟨hq.1, hsub_ball hq.2⟩)
            (hscale_null r hr (hG_cones y' hy'A).1)
        have hsub : {q | 1 * ⟪q, ν⟫ < 0} ∩ ball v δ ⊆
            (((fun q ↦ z + r • q) ⁻¹' s) ∩ ball v δ) ∪ D r := by
          intro q ⟨hqH, hqB⟩
          rw [mem_ofPred_eq, one_mul] at hqH
          by_cases hqs : q ∈ (fun q ↦ z + r • q) ⁻¹' s
          · exact Or.inl ⟨hqs, hqB⟩
          · exact Or.inr ⟨Or.inr ⟨hqH, hqs⟩, ball_subset_closedBall hqB⟩
        calc volume ({q | 1 * ⟪q, ν⟫ < 0} ∩ ball v δ)
            ≤ volume ((((fun q ↦ z + r • q) ⁻¹' s) ∩ ball v δ) ∪ D r) := measure_mono hsub
          _ ≤ volume (((fun q ↦ z + r • q) ⁻¹' s) ∩ ball v δ) + volume (D r) :=
              measure_union_le _ _
          _ = volume (D r) := by rw [hr0, zero_add]
      · have hr0 : volume (ball v δ \ ((fun q ↦ z + r • q) ⁻¹' s)) = 0 :=
          measure_mono_null (fun q hq ↦ show q ∈ _ ∧ q ∉ _ from ⟨hsub_ball hq.1, hq.2⟩)
            (hscale_null r hr (hG_cones y' hy'A).2)
        have hsub : {q | (-1) * ⟪q, ν⟫ < 0} ∩ ball v δ ⊆
            (ball v δ \ ((fun q ↦ z + r • q) ⁻¹' s)) ∪ D r := by
          intro q ⟨hqH, hqB⟩
          rw [mem_ofPred_eq] at hqH
          have hpos : 0 < ⟪q, ν⟫ := by linarith
          by_cases hqs : q ∈ (fun q ↦ z + r • q) ⁻¹' s
          · exact Or.inr ⟨Or.inl ⟨hqs, not_lt.mpr hpos.le⟩, ball_subset_closedBall hqB⟩
          · exact Or.inl ⟨hqB, hqs⟩
        calc volume ({q | (-1) * ⟪q, ν⟫ < 0} ∩ ball v δ)
            ≤ volume ((ball v δ \ ((fun q ↦ z + r • q) ⁻¹' s)) ∪ D r) := measure_mono hsub
          _ ≤ volume (ball v δ \ ((fun q ↦ z + r • q) ⁻¹' s)) + volume (D r) :=
              measure_union_le _ _
          _ = volume (D r) := by rw [hr0, zero_add]
    have hzero : volume ({q | σ * ⟪q, ν⟫ < 0} ∩ ball v δ) ≤ 0 :=
      ge_of_tendsto hblow hle_ev
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen ({q | σ * ⟪q, ν⟫ < 0} ∩ ball v δ) :=
      (isOpen_lt (continuous_const.mul (continuous_id.inner continuous_const))
        continuous_const).inter isOpen_ball
    have hpos : 0 < volume ({q | σ * ⟪q, ν⟫ < 0} ∩ ball v δ) :=
      hopen.measure_pos volume ⟨v, hlt, mem_ball_self hδ_pos⟩
    exact (hpos.trans_le hzero).false
  -- Deduce exact formula for `ν`.
  have hν_last_nn : 0 ≤ ν (Fin.last n) := by
    have h1 :
        0 < (1 : ℝ) * ((eLast n) (Fin.last n) - fderiv ℝ u x' (projInit n (eLast n))) := by
      rw [projInit_eLast, map_zero, eLast_last]; norm_num
    have h2 := hhalf 1 (Or.inl rfl) (eLast n) h1
    rwa [one_mul, inner_eLast_left] at h2
  have horth : ∀ v' : EuclideanSpace ℝ (Fin n),
      ⟪v', projInit n ν + ν (Fin.last n) • g⟫ = 0 := by
    intro v'
    have hinner_split (t : ℝ) : ⟪graphSplitCLE n (v', t), ν⟫ =
        ⟪v', projInit n ν⟫ + t * ν (Fin.last n) := by
      have hsplit : graphSplitCLE n (v', t) = graphSplitCLE n (v', 0) + t • eLast n := by
        rw [← graphSplitCLE_projInit_last (graphSplitCLE n (v', 0) + t • eLast n)]
        congr 1; ext
        · rw [map_add, map_smul, projInit_graphSplitCLE, projInit_eLast, smul_zero, add_zero]
        · change t = (graphSplitCLE n (v', 0)) (Fin.last n) + t * (eLast n) (Fin.last n)
          rw [graphSplitCLE_last, eLast_last]; ring
      rw [hsplit, inner_add_left, inner_graphSplitCLE_zero, real_inner_smul_left, inner_eLast_left]
    have hside (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        0 ≤ σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫ := by
      by_contra hlt
      push Not at hlt
      set η := -(σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫) / (|ν (Fin.last n)| + 1)
      have hη_pos : 0 < η := div_pos (neg_pos.mpr hlt) (by positivity)
      have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have h1 : 0 < σ * ((graphSplitCLE n (v', ⟪g, v'⟫ + σ * η)) (Fin.last n) -
          fderiv ℝ u x' (projInit n (graphSplitCLE n (v', ⟪g, v'⟫ + σ * η)))) := by
        rw [projInit_graphSplitCLE, graphSplitCLE_last, ← inner_gradient_eq_fderiv]
        have heq : σ * (⟪g, v'⟫ + σ * η - ⟪g, v'⟫) = (σ * σ) * η := by ring
        rw [heq, hσ_sq, one_mul]; exact hη_pos
      have h2 := hhalf σ hσ _ h1
      rw [hinner_split] at h2
      have h3 : ⟪v', projInit n ν + ν (Fin.last n) • g⟫ =
          ⟪v', projInit n ν⟫ + ⟪g, v'⟫ * ν (Fin.last n) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_comm g v']; ring
      have h4 : σ * (⟪v', projInit n ν⟫ + (⟪g, v'⟫ + σ * η) * ν (Fin.last n)) =
          σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫ + η * ν (Fin.last n) := by
        rw [h3]
        have : σ * (⟪v', projInit n ν⟫ + (⟪g, v'⟫ + σ * η) * ν (Fin.last n)) =
            σ * (⟪v', projInit n ν⟫ + ⟪g, v'⟫ * ν (Fin.last n)) +
              (σ * σ) * (η * ν (Fin.last n)) := by ring
        rw [this, hσ_sq, one_mul]
      rw [h4] at h2
      have h5 : η * ν (Fin.last n) ≤ -(σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫) *
          (|ν (Fin.last n)| / (|ν (Fin.last n)| + 1)) := by
        have := mul_le_mul_of_nonneg_left (le_abs_self (ν (Fin.last n))) hη_pos.le
        dsimp only [η] at this ⊢
        linarith [show -(σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫) /
            (|ν (Fin.last n)| + 1) * |ν (Fin.last n)| =
            -(σ * ⟪v', projInit n ν + ν (Fin.last n) • g⟫) *
              (|ν (Fin.last n)| / (|ν (Fin.last n)| + 1)) by ring]
      have h6 : |ν (Fin.last n)| / (|ν (Fin.last n)| + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    have hge := hside 1 (Or.inl rfl)
    have hle := hside (-1) (Or.inr rfl)
    linarith
  have hproj_eq : projInit n ν = -(ν (Fin.last n) • g) := by
    have h0 := horth (projInit n ν + ν (Fin.last n) • g)
    rw [inner_self_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hnorm1 : ‖ν‖ = 1 := norm_outerNormal hz_rb
  have hsq : ν (Fin.last n) ^ 2 * (1 + ‖g‖ ^ 2) = 1 := by
    have h1 := norm_sq_eq_projInit_add_last ν
    rw [hnorm1, one_pow, hproj_eq, norm_neg, norm_smul, Real.norm_of_nonneg hν_last_nn,
      mul_pow] at h1
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlast_eq : ν (Fin.last n) = (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ := by
    have hsq2 : (ν (Fin.last n) * Real.sqrt (1 + ‖g‖ ^ 2)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]; exact hsq
    have hprod : ν (Fin.last n) * Real.sqrt (1 + ‖g‖ ^ 2) = 1 := by
      nlinarith [mul_nonneg hν_last_nn hsqrt_pos.le]
    exact eq_inv_of_mul_eq_one_left hprod
  exact ⟨hlast_eq, by rw [hproj_eq, hlast_eq]⟩

end ConeAndNormalCoincidence

section StationaryVerticalTest

/-- Testing stationarity of a global perimeter minimizer along the vertical `C¹` vector field
`X(z) = (φ (projInit n z) * ζ (z_n)) • eLast n` yields
`∫_{∂*s ∩ C_{1/2,1/2}} ⟪∇φ (π z), π ν_s(z)⟫ (ν_s(z))_n dμHE[n] = 0`. -/
theorem integral_inner_gradient_outerNormal_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (hheight : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |z (Fin.last n)| ≤ 1 / 8)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 (1 / 2)) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      ⟪gradient φ (projInit n z), projInit n (outerNormal volume (⊤ : Opens _) s z)⟫ *
        outerNormal volume (⊤ : Opens _) s z (Fin.last n) ∂μHE[n] = 0 := by
  let ζ : ℝ → ℝ := fun t ↦ smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (t ^ 2)
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ :=
    (contDiff_smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2)).comp (contDiff_id.pow 2)
  have hζ_one : ∀ t : ℝ, |t| ≤ 1 / 4 → ζ t = 1 := fun t ht ↦
    smoothStepDown_eq_one (by norm_num) (by rw [← sq_abs t]; nlinarith [abs_nonneg t])
  have hζ_zero : ∀ t : ℝ, 3 / 8 ≤ |t| → ζ t = 0 := fun t ht ↦
    smoothStepDown_eq_zero (by norm_num) (by
      have hsq : (3 / 8 : ℝ) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      exact hsq)
  let X : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ (φ (projInit n z) * ζ (z (Fin.last n))) • eLast n
  have hX_cd : ContDiff ℝ 1 X := by
    have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ φ (projInit n z)) :=
      hφ_cd.comp (projInit n).contDiff
    have h2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ζ (z (Fin.last n))) :=
      (hζ_cd.of_le (by simp)).comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff
    exact (h1.mul h2).smul contDiff_const
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    graphSplitCLE n '' (tsupport φ ×ˢ Icc (-(3 / 8 : ℝ)) (3 / 8))
  have hK_cpt : IsCompact K :=
    (hφ_hc.isCompact.prod isCompact_Icc).image (graphSplitCLE n).continuous
  have hK_sub : K ⊆ openCylinder (1 / 2) (1 / 2) := by
    rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
    exact graphSplitCLE_mem_openCylinder_iff.mpr
      ⟨hφ_supp hx', by linarith [ht.1], by linarith [ht.2]⟩
  have hX_tsupp : tsupport X ⊆ K := by
    refine closure_minimal (fun z hz ↦ ?_) hK_cpt.isClosed
    have hne : φ (projInit n z) * ζ (z (Fin.last n)) ≠ 0 := fun h0 ↦ hz (by simp [X, h0])
    have hφ_ne : φ (projInit n z) ≠ 0 := left_ne_zero_of_mul hne
    have hζ_ne : ζ (z (Fin.last n)) ≠ 0 := right_ne_zero_of_mul hne
    have ht_bd : |z (Fin.last n)| ≤ 3 / 8 := by
      by_contra hgt; push Not at hgt; exact hζ_ne (hζ_zero _ hgt.le)
    refine ⟨(projInit n z, z (Fin.last n)), ⟨subset_tsupport φ hφ_ne, abs_le.mp ht_bd⟩,
      graphSplitCLE_projInit_last z⟩
  have hX_hc : HasCompactSupport X :=
    HasCompactSupport.of_support_subset_isCompact hK_cpt ((subset_tsupport X).trans hX_tsupp)
  have hdim : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hstat := (hs.isStationaryVarifoldOn_perimeterVarifold hdim).2
    ⟨hX_cd, hX_hc, subset_univ _⟩
  rw [varifoldFirstVariation_perimeterVarifold hX_cd] at hstat
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  rw [hfin] at hstat
  have hrestrict : ∫ z in reducedBoundary volume (⊤ : Opens _) s,
      tangentialDivergence (tangentProj (outerNormal volume (⊤ : Opens _) s z)) X z ∂μHE[n] =
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
        tangentialDivergence
          (tangentProj (outerNormal volume (⊤ : Opens _) s z)) X z ∂μHE[n] := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μHE[n])
      measurableSet_reducedBoundary_measurability inter_subset_left fun z hz ↦ ?_
    have hz_notK : z ∉ tsupport X := fun h ↦ hz.2 ⟨hz.1, hK_sub (hX_tsupp h)⟩
    have h0 : X =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_notK
    rw [tangentialDivergence_tangentProj, h0.fderiv_eq]
    simp
  rw [hrestrict] at hstat
  have hpt : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      tangentialDivergence (tangentProj (outerNormal volume (⊤ : Opens _) s z)) X z =
        -(⟪gradient φ (projInit n z), projInit n (outerNormal volume (⊤ : Opens _) s z)⟫ *
          outerNormal volume (⊤ : Opens _) s z (Fin.last n)) := by
    intro z hz
    have hzh : |z (Fin.last n)| < 1 / 4 := (hheight z hz).trans_lt (by norm_num)
    have hX_ev : X =ᶠ[𝓝 z] fun w ↦ φ (projInit n w) • eLast n := by
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (n + 1)) | |w (Fin.last n)| < 1 / 4} :=
        isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous.abs continuous_const
      filter_upwards [hopen.mem_nhds hzh] with w hw
      simp only [X, hζ_one (w (Fin.last n)) hw.le, mul_one]
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
      (fderiv ℝ φ (projInit n z)).comp (projInit n)
    have hfd : HasFDerivAt X (L.smulRight (eLast n)) z := by
      have h1 : HasFDerivAt (fun w ↦ φ (projInit n w) • eLast n) (L.smulRight (eLast n)) z :=
        ((hφ_cd.differentiable one_ne_zero (projInit n z)).hasFDerivAt.comp z
          (projInit n).hasFDerivAt).smul_const (eLast n)
      exact h1.congr_of_eventuallyEq hX_ev
    rw [tangentialDivergence_tangentProj, hfd.fderiv]
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        ((L.smulRight (eLast n)) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) = 0 := by
      have heq : ((L.smulRight (eLast n)) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) =
          (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ).smulRight (eLast n) := by
        ext w; simp
      rw [heq, LinearMap.trace_smulRight]
      change fderiv ℝ φ (projInit n z) (projInit n (eLast n)) = 0
      rw [projInit_eLast, map_zero]
    rw [htr, zero_sub]
    congr 1
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_eLast_left]
    change fderiv ℝ φ (projInit n z) (projInit n (outerNormal volume (⊤ : Opens _) s z)) *
        outerNormal volume (⊤ : Opens _) s z (Fin.last n) = _
    rw [inner_gradient_eq_fderiv]
  have hcongr := setIntegral_congr_fun (μ := μHE[n])
    (measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder _ _).measurableSet) hpt
  rw [hcongr, integral_neg, neg_eq_zero] at hstat
  exact hstat

end StationaryVerticalTest

end TauCeti
