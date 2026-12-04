module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Oriented Bi-Lipschitz Homeomorphisms and Half-Density Action on Cone $L^2$

This module develops the group $\Gamma(M)$ of orientation-preserving locally bi-Lipschitz
homeomorphisms of a smooth oriented Riemannian manifold $M$ (with or without boundary) and its
measure-preserving isometric right half-density action on `MeasureTheory.ConeL2`:

1. **Locally Lipschitz maps on manifolds with corners**: `Manifold.IsLocallyLipschitz`, closure
   under composition, inclusion of $C^1$ maps, chartwise null-set preservation, and Rademacher's
   a.e. manifold differentiability theorem `Manifold.IsLocallyLipschitz.ae_mdifferentiableAt`.
2. **Group $\Gamma(M)$ of oriented bi-Lipschitz homeomorphisms**: `Manifold.OrientedBiLipDiffeo`
   equipped with a `Group` structure (`refl`, `symm`, `trans`, `*`, `⁻¹`), canonical embedding
   `Manifold.OrientedBiLipDiffeo.ofDiffeomorph` of orientation-preserving smooth diffeomorphisms,
   strict Borel measurability and positivity a.e. of the Riemannian Jacobian
   `Manifold.OrientedBiLipDiffeo.jacobian`, and global bi-Lipschitz change-of-variables formulas
   (`map_withDensity_jacobian`, `lintegral_jacobian_mul_comp`, `integral_jacobian_smul_comp`,
   `integral_jacobian_mul_comp`) proved via the Lipschitz area formula without requiring $C^1$
   regularity.
3. **Isometric right half-density action on `ConeL2`**: `Manifold.coneAct`, invariance of the
   cone $L^2$ distance `Manifold.coneL2Dist_coneAct_right`, invariance of the cone pushforward
   measure `Manifold.conePushforwardMeasure_coneAct`, and a non-$C^1$ piecewise-linear bi-Lipschitz
   witness on $\mathbb{R}^2$.

## Main declarations

- `Manifold.IsLocallyLipschitz`, `Manifold.IsLocallyLipschitz.comp`,
  `Manifold.IsLocallyLipschitz.of_contMDiff`, `Manifold.IsLocallyLipschitz.isNullSet_image`,
  `Manifold.IsLocallyLipschitz.ae_mdifferentiableAt`
- `Manifold.OrientedBiLipDiffeo`, `Manifold.OrientedBiLipDiffeo.refl`,
  `Manifold.OrientedBiLipDiffeo.symm`, `Manifold.OrientedBiLipDiffeo.trans`,
  `Manifold.OrientedBiLipDiffeo.ofDiffeomorph`, `Manifold.OrientedBiLipDiffeo.jacobian`,
  `Manifold.OrientedBiLipDiffeo.ae_jacobian_pos`,
  `Manifold.OrientedBiLipDiffeo.map_withDensity_jacobian`,
  `Manifold.OrientedBiLipDiffeo.lintegral_jacobian_mul_comp`,
  `Manifold.OrientedBiLipDiffeo.integral_jacobian_smul_comp`,
  `Manifold.OrientedBiLipDiffeo.integral_jacobian_mul_comp`
- `Manifold.coneAct`, `Manifold.coneL2Dist_coneAct_right`,
  `Manifold.coneSourceMeasure_coneAct`, `Manifold.conePushforwardMeasure_coneAct`,
  `Manifold.exists_nonC1_orientedBiLipDiffeo_coneAct_witness`
-/

public section

open Bundle Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

noncomputable section

namespace Manifold

/-! ### 1. Locally Lipschitz Maps on Manifolds with Corners -/

section LocallyLipschitz

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- A map between manifolds with corners is locally Lipschitz if it is continuous and its local
coordinate expression `writtenInExtChartAt` around each point is Lipschitz on a neighborhood within
`range I`. On a compact manifold this coincides with $W^{1,\infty}(M, M')$. -/
def IsLocallyLipschitz (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') : Prop :=
  Continuous f ∧ ∀ x : M, ∃ K : ℝ≥0, ∃ t ∈ 𝓝[range I] (extChartAt I x x),
    LipschitzOnWith K (writtenInExtChartAt I I' x f) t

lemma isLocallyLipschitz_def (f : M → M') :
    IsLocallyLipschitz I I' f ↔
      Continuous f ∧ ∀ x : M, ∃ K : ℝ≥0, ∃ t ∈ 𝓝[range I] (extChartAt I x x),
        LipschitzOnWith K (writtenInExtChartAt I I' x f) t := Iff.rfl

lemma IsLocallyLipschitz.continuous {f : M → M'} (hf : IsLocallyLipschitz I I' f) :
    Continuous f := hf.1

lemma isLocallyLipschitz_id : IsLocallyLipschitz I I (id : M → M) := by
  refine ⟨continuous_id, fun x ↦ ⟨1, (extChartAt I x).target,
    extChartAt_target_mem_nhdsWithin x, ?_⟩⟩
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
  change dist (extChartAt I x ((extChartAt I x).symm z))
    (extChartAt I x ((extChartAt I x).symm w)) ≤ 1 * dist z w
  rw [(extChartAt I x).right_inv hz, (extChartAt I x).right_inv hw, one_mul]

/-- Every $C^1$ map between manifolds with corners is locally Lipschitz. -/
theorem IsLocallyLipschitz.of_contMDiff {f : M → M'} (hf : ContMDiff I I' 1 f) :
    IsLocallyLipschitz I I' f :=
  ⟨hf.continuous, fun _ ↦ ((contMDiffAt_iff.mp hf.contMDiffAt).2).exists_lipschitzOnWith
    I.convex_range⟩

/-- Locally Lipschitz maps between manifolds with corners are closed under composition. -/
theorem IsLocallyLipschitz.comp {g : M' → M''} {f : M → M'}
    (hg : IsLocallyLipschitz I' I'' g) (hf : IsLocallyLipschitz I I' f) :
    IsLocallyLipschitz I I'' (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun x ↦ ?_⟩
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hf.2 x
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hg.2 (f x)
  let zx := extChartAt I x x
  have hw_cont : ContinuousWithinAt (writtenInExtChartAt I I' x f) (range I) zx :=
    (hL₁.continuousOn _ (mem_of_mem_nhdsWithin (mem_range_self _) ht₁)).mono_of_mem_nhdsWithin
      ht₁
  have hpre_t₂ : writtenInExtChartAt I I' x f ⁻¹' t₂ ∈ 𝓝[range I] zx := by
    have hw_zx : writtenInExtChartAt I I' x f zx = extChartAt I' (f x) (f x) := by
      simp [writtenInExtChartAt, zx]
    have htend : Tendsto (writtenInExtChartAt I I' x f) (𝓝[range I] zx)
        (𝓝[range I'] (extChartAt I' (f x) (f x))) := by
      rw [← hw_zx]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_cont
        (Eventually.of_forall fun _ ↦ mem_range_self _)
    exact htend ht₂
  have hsymm_cont : ContinuousWithinAt (extChartAt I x).symm (range I) zx :=
    (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  have hpre_src : (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source) ∈
      𝓝[range I] zx := by
    refine hsymm_cont.preimage_mem_nhdsWithin' ?_
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact nhdsWithin_le_nhds
      (hf.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (f x)))
  let t := t₁ ∩ ((extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source) ∩
    writtenInExtChartAt I I' x f ⁻¹' t₂)
  refine ⟨K₂ * K₁, t,
    Filter.inter_mem ht₁ (Filter.inter_mem
      (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) hpre_src) hpre_t₂), ?_⟩
  have hmaps : Set.MapsTo (writtenInExtChartAt I I' x f) t t₂ := fun _ hz ↦ hz.2.2
  have hcomp := hL₂.comp (hL₁.mono inter_subset_left) hmaps
  refine LipschitzOnWith.of_dist_le_mul fun z (hz : z ∈ t) w (hw : w ∈ t) ↦ ?_
  have hle := hcomp.dist_le_mul z hz w hw
  have hfz : f ((extChartAt I x).symm z) ∈ (extChartAt I' (f x)).source := hz.2.1.2
  have hfw : f ((extChartAt I x).symm w) ∈ (extChartAt I' (f x)).source := hw.2.1.2
  change dist (extChartAt I'' (g (f x)) (g (f ((extChartAt I x).symm z))))
      (extChartAt I'' (g (f x)) (g (f ((extChartAt I x).symm w)))) ≤ ↑(K₂ * K₁) * dist z w
  simpa only [writtenInExtChartAt, Function.comp_apply,
    (extChartAt I' (f x)).left_inv hfz, (extChartAt I' (f x)).left_inv hfw] using hle

/-- Read in arbitrary preferred charts at `α` and `β`, a locally Lipschitz map is locally
Lipschitz on the chart image of `(chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source`. -/
theorem IsLocallyLipschitz.locallyLipschitzOn_extChartAt [IsManifold I 1 M] [IsManifold I' 1 M']
    {f : M → M'} (hf : IsLocallyLipschitz I I' f) (α : M) (β : M') :
    LocallyLipschitzOn
      (extChartAt I α '' ((chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source))
      (extChartAt I' β ∘ f ∘ (extChartAt I α).symm) := by
  rintro _ ⟨x, ⟨hxα, hfxβ⟩, rfl⟩
  have hxα' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  obtain ⟨K₀, t₀, ht₀, hL₀⟩ := hf.2 x
  have htr₁ : ContDiffWithinAt ℝ 1 (extChartAt I x ∘ (extChartAt I α).symm) (range I)
      (extChartAt I α x) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt' (mem_chart_source H x)).comp_contMDiffWithinAt_of_eq
      (contMDiffWithinAt_extChartAt_symm_range α ((extChartAt I α).map_source hxα'))
      ((extChartAt I α).left_inv hxα')
  have htr₂ : ContDiffWithinAt ℝ 1 (extChartAt I' β ∘ (extChartAt I' (f x)).symm) (range I')
      (extChartAt I' (f x) (f x)) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt' hfxβ).comp_contMDiffWithinAt_of_eq
      (contMDiffWithinAt_extChartAt_symm_range_self (f x))
      ((extChartAt I' (f x)).left_inv (mem_extChartAt_source (f x)))
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := htr₁.exists_lipschitzOnWith I.convex_range
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := htr₂.exists_lipschitzOnWith I'.convex_range
  let φ₁ : E → E := extChartAt I x ∘ (extChartAt I α).symm
  let w₀ : E → E' := writtenInExtChartAt I I' x f
  have hφ₁_val : φ₁ (extChartAt I α x) = extChartAt I x x :=
    congrArg (extChartAt I x) ((extChartAt I α).left_inv hxα')
  have hφ₁_tend :
      Tendsto φ₁ (𝓝[range I] (extChartAt I α x)) (𝓝[range I] (extChartAt I x x)) := by
    rw [← hφ₁_val]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htr₁.continuousWithinAt
      (Eventually.of_forall fun z ↦ mem_range_self _)
  have hzx_rng : extChartAt I x x ∈ range I := mem_range_self _
  have hw₀_cont : ContinuousWithinAt w₀ (range I) (extChartAt I x x) :=
    (hL₀.continuousOn _ (mem_of_mem_nhdsWithin hzx_rng ht₀)).mono_of_mem_nhdsWithin ht₀
  have hw₀_tend : Tendsto w₀ (𝓝[range I] (extChartAt I x x))
      (𝓝[range I'] (extChartAt I' (f x) (f x))) := by
    have hval : w₀ (extChartAt I x x) = extChartAt I' (f x) (f x) := by
      simp [w₀, writtenInExtChartAt]
    rw [← hval]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw₀_cont
      (Eventually.of_forall fun z ↦ mem_range_self _)
  have hsymm_cont : ContinuousWithinAt (extChartAt I α).symm (range I) (extChartAt I α x) :=
    (continuousOn_extChartAt_symm α _
      ((extChartAt I α).map_source hxα')).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem ((extChartAt I α).map_source hxα'))
  have hpre_src : (extChartAt I α).symm ⁻¹'
      ((extChartAt I x).source ∩ f ⁻¹' (extChartAt I' (f x)).source) ∈
      𝓝[range I] (extChartAt I α x) := by
    refine hsymm_cont.preimage_mem_nhdsWithin' ?_
    rw [(extChartAt I α).left_inv hxα']
    exact nhdsWithin_le_nhds (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x)
      (hf.continuous.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := I') (f x))))
  let W := extChartAt I α '' ((chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source)
  have hW_sub : W ⊆ range I := by
    rintro _ ⟨y, ⟨hyα, _⟩, rfl⟩
    exact extChartAt_target_subset_range α
      ((extChartAt I α).map_source (by rwa [extChartAt_source]))
  let s₀ := t₁ ∩ φ₁ ⁻¹' t₀
  let s₁ := s₀ ∩ (w₀ ∘ φ₁) ⁻¹' t₂
  let t := s₁ ∩ (extChartAt I α).symm ⁻¹'
    ((extChartAt I x).source ∩ f ⁻¹' (extChartAt I' (f x)).source)
  refine ⟨K₂ * (K₀ * K₁), t,
    nhdsWithin_mono _ hW_sub <| Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem ht₁ (hφ₁_tend ht₀))
      ((hw₀_tend.comp hφ₁_tend) ht₂)) hpre_src, ?_⟩
  have h01 : LipschitzOnWith (K₀ * K₁) (w₀ ∘ φ₁) s₀ :=
    hL₀.comp (hL₁.mono inter_subset_left) fun _ hz ↦ hz.2
  have hcomp : LipschitzOnWith (K₂ * (K₀ * K₁))
      ((extChartAt I' β ∘ (extChartAt I' (f x)).symm) ∘ (w₀ ∘ φ₁)) t :=
    hL₂.comp (h01.mono (inter_subset_left.trans inter_subset_left)) fun _ hz ↦ hz.1.2
  refine LipschitzOnWith.of_dist_le_mul fun z (hz : z ∈ t) w (hw : w ∈ t) ↦ ?_
  have hle := hcomp.dist_le_mul z hz w hw
  have hzx : (extChartAt I α).symm z ∈ (extChartAt I x).source := hz.2.1
  have hzw : (extChartAt I α).symm w ∈ (extChartAt I x).source := hw.2.1
  have hfz : f ((extChartAt I α).symm z) ∈ (extChartAt I' (f x)).source := hz.2.2
  have hfw : f ((extChartAt I α).symm w) ∈ (extChartAt I' (f x)).source := hw.2.2
  change dist (extChartAt I' β (f ((extChartAt I α).symm z)))
      (extChartAt I' β (f ((extChartAt I α).symm w))) ≤ ↑(K₂ * (K₀ * K₁)) * dist z w
  simpa only [w₀, φ₁, writtenInExtChartAt, Function.comp_apply, (extChartAt I x).left_inv hzx,
    (extChartAt I x).left_inv hzw, (extChartAt I' (f x)).left_inv hfz,
    (extChartAt I' (f x)).left_inv hfw] using hle

/-- Locally Lipschitz maps between finite-dimensional manifolds of nondecreasing dimension preserve
chartwise null sets (`TauCeti.IsNullSet`). -/
theorem IsLocallyLipschitz.isNullSet_image [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
    [IsManifold I 1 M] [IsManifold I' 1 M'] [LindelofSpace M]
    (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ E')
    {f : M → M'} (hf : IsLocallyLipschitz I I' f) {s : Set M} (hs : TauCeti.IsNullSet I s) :
    TauCeti.IsNullSet I' (f '' s) := by
  refine TauCeti.isNullSet_image_of_forall_addHaar_image_extChartAt (I := I) fun α β ν _ ↦ ?_
  let U := extChartAt I α '' ((chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source)
  let A := extChartAt I α '' (s ∩ (chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source)
  have hAU : A ⊆ U := image_mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  have hA_null : Measure.addHaar A = 0 := by
    refine measure_mono_null ?_ (hs.chartwise α Measure.addHaar)
    exact image_mono fun _ hx ↦ ⟨hx.1.1, by simpa only [extChartAt_source] using hx.1.2⟩
  have hloc := hf.locallyLipschitzOn_extChartAt α β
  have hcov_pt : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ K, LipschitzOnWith K
      (extChartAt I' β ∘ f ∘ (extChartAt I α).symm) (U ∩ V) := by
    intro z hz
    obtain ⟨K, t, ht, hK⟩ := hloc hz
    obtain ⟨V, hV, hzV, hVt⟩ := mem_nhdsWithin.1 ht
    exact ⟨V, hV, hzV, K, hK.mono ((inter_comm U V).subset.trans hVt)⟩
  choose! V hV hzV K hK using hcov_pt
  obtain ⟨c, hcs, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z ↦ U ∩ V z) fun z hz ↦ inter_mem_nhdsWithin U ((hV z hz).mem_nhds (hzV z hz))
  have hA_sub : A ⊆ ⋃ z ∈ c, A ∩ (U ∩ V z) := fun w hw ↦ by
    obtain ⟨z, hzc, hwz⟩ := mem_iUnion₂.1 (hcov (hAU hw))
    exact mem_iUnion₂.2 ⟨z, hzc, hw, hwz⟩
  refine measure_mono_null (image_mono hA_sub) ?_
  rw [image_iUnion₂]
  refine (measure_biUnion_null_iff hc).2 fun z hzc ↦ ?_
  exact (hK z (hcs hzc) |>.mono inter_subset_right).addHaar_image_eq_zero
    Measure.addHaar ν hdim (measure_mono_null inter_subset_left hA_null)

/-- **Rademacher's theorem on Riemannian manifolds**: a locally Lipschitz map is manifold
differentiable at `riemannianVolume`-almost every point. -/
theorem IsLocallyLipschitz.ae_mdifferentiableAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I 1 M] [IsManifold I' 1 M'] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [LindelofSpace M']
    {f : M → M'} (hf : IsLocallyLipschitz I I' f) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M, MDifferentiableAt I I' f x := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨t₁, ht₁, hcov₁⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  obtain ⟨t₂, ht₂, hcov₂⟩ := LindelofSpace.elim_nhds_subcover
    (fun y : M' ↦ (chartAt H' y).source) fun y ↦ chart_source_mem_nhds H' y
  rw [ae_iff]
  have hsub : {x : M | ¬ MDifferentiableAt I I' f x} ⊆
      ⋃ α ∈ t₁, ⋃ β ∈ t₂,
        {x : M | x ∈ (chartAt H α).source ∧ f x ∈ (chartAt H' β).source ∧
          ¬ MDifferentiableAt I I' f x} := fun x hx ↦ by
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hcov₁ ▸ mem_univ x)
    obtain ⟨β, hβ, hfxβ⟩ := mem_iUnion₂.1 (hcov₂ ▸ mem_univ (f x))
    exact mem_iUnion₂.2 ⟨α, hα, mem_iUnion₂.2 ⟨β, hβ, hxα, hfxβ, hx⟩⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff ht₁).2 fun α _ ↦
    (measure_biUnion_null_iff ht₂).2 fun β _ ↦ ?_)
  let W := (chartAt H α).source ∩ f ⁻¹' (chartAt H' β).source
  have hW_sub : {x : M | x ∈ (chartAt H α).source ∧ f x ∈ (chartAt H' β).source ∧
      ¬ MDifferentiableAt I I' f x} ⊆ (extChartAt I α).source := fun _ hx ↦ by
    simpa only [extChartAt_source] using hx.1
  rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset hW_sub (Module.finBasis ℝ E).addHaar]
  have hrad := (hf.locallyLipschitzOn_extChartAt α β).ae_differentiableWithinAt_of_mem
    (μ := (Module.finBasis ℝ E).addHaar)
  rw [ae_iff] at hrad
  refine measure_mono_null ?_ hrad
  rintro _ ⟨x, ⟨hxα, hfxβ, hnd⟩, rfl⟩
  simp only [Set.mem_ofPred_eq, not_imp]
  refine ⟨⟨x, ⟨hxα, hfxβ⟩, rfl⟩, fun hdiff ↦ hnd ?_⟩
  rw [mdifferentiableAt_iff_of_mem_source hxα hfxβ]
  refine ⟨hf.continuous.continuousAt, hdiff.mono_of_mem_nhdsWithin ?_⟩
  have hW_open : IsOpen W :=
    (chartAt H α).open_source.inter ((chartAt H' β).open_source.preimage hf.continuous)
  have hx' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  rw [← map_extChartAt_nhds' hx']
  exact Filter.image_mem_map (hW_open.mem_nhds ⟨hxα, hfxβ⟩)

end LocallyLipschitz

/-! ### 2. Oriented Bi-Lipschitz Homeomorphisms and Change of Variables -/

section OrientedBiLipDiffeo

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

/-- The group $\Gamma(M)$ of orientation-preserving locally bi-Lipschitz homeomorphisms of an
oriented smooth Riemannian manifold $M$ (with or without boundary). On a compact manifold $M$,
these are precisely the bi-Lipschitz homeomorphisms in $W^{1,\infty}(M, M)$ with positive
orientation-preserving Jacobian determinant almost everywhere. -/
structure OrientedBiLipDiffeo (o : TauCeti.Manifold.Orientation I M ι) where
  /-- The underlying homeomorphism of `M`. -/
  toHomeomorph : M ≃ₜ M
  /-- The forward map is locally Lipschitz in preferred charts. -/
  locallyLipschitz_toFun : IsLocallyLipschitz I I toHomeomorph
  /-- The inverse map is locally Lipschitz in preferred charts. -/
  locallyLipschitz_invFun : IsLocallyLipschitz I I toHomeomorph.symm
  /-- The differential is orientation-preserving at `riemannianVolume`-almost every point. -/
  ae_isOrientationPreservingAt :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o toHomeomorph x

namespace OrientedBiLipDiffeo

variable {o : TauCeti.Manifold.Orientation I M ι}

/-- `FunLike` instance coercing an `OrientedBiLipDiffeo o` to its underlying homeomorphism. -/
instance instFunLike : FunLike (OrientedBiLipDiffeo o) M M where
  coe γ := γ.toHomeomorph
  coe_injective := fun γ₁ γ₂ h ↦ by
    cases γ₁; cases γ₂; congr; exact DFunLike.coe_injective h

/-- Extensionality for `OrientedBiLipDiffeo o` by pointwise equality on `M`. -/
@[ext]
theorem ext {γ₁ γ₂ : OrientedBiLipDiffeo o} (h : ∀ x, γ₁ x = γ₂ x) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

@[simp, grind =]
lemma coe_toHomeomorph (γ : OrientedBiLipDiffeo o) : (γ.toHomeomorph : M → M) = γ := rfl

lemma continuous (γ : OrientedBiLipDiffeo o) : Continuous γ := γ.toHomeomorph.continuous

lemma measurable (γ : OrientedBiLipDiffeo o) : Measurable γ := γ.continuous.measurable

lemma measurableEmbedding (γ : OrientedBiLipDiffeo o) : MeasurableEmbedding γ :=
  γ.toHomeomorph.measurableEmbedding

lemma bijective (γ : OrientedBiLipDiffeo o) : Bijective γ := γ.toHomeomorph.bijective

lemma injective (γ : OrientedBiLipDiffeo o) : Injective γ := γ.toHomeomorph.injective

lemma surjective (γ : OrientedBiLipDiffeo o) : Surjective γ := γ.toHomeomorph.surjective

/-- Identity element of `Manifold.OrientedBiLipDiffeo`. -/
@[expose] def refl (o : TauCeti.Manifold.Orientation I M ι) : OrientedBiLipDiffeo o where
  toHomeomorph := Homeomorph.refl M
  locallyLipschitz_toFun := isLocallyLipschitz_id
  locallyLipschitz_invFun := isLocallyLipschitz_id
  ae_isOrientationPreservingAt :=
    Eventually.of_forall (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o)

@[simp, grind =]
lemma refl_apply (x : M) : (refl o) x = x := rfl

@[simp, grind =]
lemma coe_refl : ⇑(refl o) = id := rfl

/-- Preimage of a `riemannianVolume`-null set under an `OrientedBiLipDiffeo` is null. -/
lemma measure_preimage_eq_zero (γ : OrientedBiLipDiffeo o) {s : Set M}
    (hs : TauCeti.riemannianVolume I M s = 0) :
    TauCeti.riemannianVolume I M (γ ⁻¹' s) = 0 := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hnull : TauCeti.IsNullSet I s := TauCeti.isNullSet_iff_riemannianVolume_eq_zero.2 hs
  have heq : γ ⁻¹' s = γ.toHomeomorph.symm '' s := by
    ext x; simp [γ.toHomeomorph.symm_apply_eq]
  rw [heq]
  exact (γ.locallyLipschitz_invFun.isNullSet_image le_rfl hnull).riemannianVolume_eq_zero

/-- Image of a `riemannianVolume`-null set under an `OrientedBiLipDiffeo` is null. -/
lemma measure_image_eq_zero (γ : OrientedBiLipDiffeo o) {s : Set M}
    (hs : TauCeti.riemannianVolume I M s = 0) :
    TauCeti.riemannianVolume I M (γ '' s) = 0 := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hnull : TauCeti.IsNullSet I s := TauCeti.isNullSet_iff_riemannianVolume_eq_zero.2 hs
  exact (γ.locallyLipschitz_toFun.isNullSet_image le_rfl hnull).riemannianVolume_eq_zero

/-- Diagrammatic composition `γ₁.trans γ₂` (`x ↦ γ₂ (γ₁ x)`) of two oriented bi-Lipschitz
homeomorphisms. -/
@[expose] def trans (γ₁ γ₂ : OrientedBiLipDiffeo o) : OrientedBiLipDiffeo o where
  toHomeomorph := γ₁.toHomeomorph.trans γ₂.toHomeomorph
  locallyLipschitz_toFun := γ₂.locallyLipschitz_toFun.comp γ₁.locallyLipschitz_toFun
  locallyLipschitz_invFun := γ₁.locallyLipschitz_invFun.comp γ₂.locallyLipschitz_invFun
  ae_isOrientationPreservingAt := by
    have h₂ : ∀ᵐ x ∂TauCeti.riemannianVolume I M,
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o γ₂ (γ₁ x) := by
      rw [ae_iff]
      exact γ₁.measure_preimage_eq_zero (ae_iff.1 γ₂.ae_isOrientationPreservingAt)
    filter_upwards [γ₁.ae_isOrientationPreservingAt, h₂] with x hx₁ hx₂
    exact hx₂.comp hx₁

@[simp, grind =]
lemma trans_apply (γ₁ γ₂ : OrientedBiLipDiffeo o) (x : M) :
    (γ₁.trans γ₂) x = γ₂ (γ₁ x) := rfl

@[simp, grind =]
lemma coe_trans (γ₁ γ₂ : OrientedBiLipDiffeo o) :
    ⇑(γ₁.trans γ₂) = γ₂ ∘ γ₁ := rfl

/-- Inverse of an `OrientedBiLipDiffeo`. -/
@[expose] def symm (γ : OrientedBiLipDiffeo o) : OrientedBiLipDiffeo o where
  toHomeomorph := γ.toHomeomorph.symm
  locallyLipschitz_toFun := γ.locallyLipschitz_invFun
  locallyLipschitz_invFun := γ.locallyLipschitz_toFun
  ae_isOrientationPreservingAt := by
    have hdiff := γ.locallyLipschitz_invFun.ae_mdifferentiableAt
    have hγ_at_symm : ∀ᵐ y ∂TauCeti.riemannianVolume I M,
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o γ (γ.toHomeomorph.symm y) := by
      rw [ae_iff]
      have heq : {y : M | ¬ TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o γ
          (γ.toHomeomorph.symm y)} =
          γ '' {x : M | ¬ TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o γ x} := by
        ext y; constructor
        · intro hy; exact ⟨γ.toHomeomorph.symm y, hy, γ.toHomeomorph.apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          change ¬ TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o γ
            (γ.toHomeomorph.symm (γ.toHomeomorph x))
          rwa [γ.toHomeomorph.symm_apply_apply x]
      rw [heq]
      exact γ.measure_image_eq_zero (ae_iff.1 γ.ae_isOrientationPreservingAt)
    filter_upwards [hdiff, hγ_at_symm] with y hy_diff hy_pres
    refine hy_pres.of_comp ?_ hy_diff
    have hid : (⇑γ ∘ ⇑γ.toHomeomorph.symm) = id := funext γ.toHomeomorph.apply_symm_apply
    rw [hid]
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o y

@[simp, grind =]
lemma symm_symm (γ : OrientedBiLipDiffeo o) : γ.symm.symm = γ := by ext x; rfl

@[simp, grind =]
lemma apply_symm_apply (γ : OrientedBiLipDiffeo o) (x : M) : γ (γ.symm x) = x :=
  γ.toHomeomorph.apply_symm_apply x

@[simp, grind =]
lemma symm_apply_apply (γ : OrientedBiLipDiffeo o) (x : M) : γ.symm (γ x) = x :=
  γ.toHomeomorph.symm_apply_apply x

@[simp, grind =]
lemma trans_symm (γ : OrientedBiLipDiffeo o) : γ.trans γ.symm = refl o := by
  ext x; exact γ.symm_apply_apply x

@[simp, grind =]
lemma symm_trans (γ : OrientedBiLipDiffeo o) : γ.symm.trans γ = refl o := by
  ext x; exact γ.apply_symm_apply x

/-- Group structure on `OrientedBiLipDiffeo o` with multiplication `γ₁ * γ₂ = γ₂.trans γ₁`. -/
instance instGroup : Group (OrientedBiLipDiffeo o) where
  mul γ₁ γ₂ := γ₂.trans γ₁
  one := refl o
  inv := symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel γ := γ.trans_symm

@[simp, grind =]
lemma mul_apply (γ₁ γ₂ : OrientedBiLipDiffeo o) (x : M) :
    (γ₁ * γ₂) x = γ₁ (γ₂ x) := rfl

@[simp, grind =]
lemma one_apply (x : M) : (1 : OrientedBiLipDiffeo o) x = x := rfl

@[simp, grind =]
lemma inv_eq_symm (γ : OrientedBiLipDiffeo o) : γ⁻¹ = γ.symm := rfl

/-- Canonical embedding of a smooth orientation-preserving diffeomorphism
$\varphi : M \simeq_m^\infty M$ into $\Gamma(M)$. -/
@[expose] def ofDiffeomorph (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ x : M, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o φ x) :
    OrientedBiLipDiffeo o where
  toHomeomorph := φ.toHomeomorph
  locallyLipschitz_toFun := IsLocallyLipschitz.of_contMDiff (φ.contMDiff.of_le (by simp))
  locallyLipschitz_invFun := IsLocallyLipschitz.of_contMDiff (φ.symm.contMDiff.of_le (by simp))
  ae_isOrientationPreservingAt := Eventually.of_forall hφ

@[simp, grind =]
lemma ofDiffeomorph_apply (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ x : M, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o φ x) (x : M) :
    ofDiffeomorph φ hφ x = φ x := by
  change φ.toHomeomorph x = φ x; rw [φ.coe_toHomeomorph]

@[simp, grind =]
lemma ofDiffeomorph_symm (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ x : M, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o φ x) :
    (ofDiffeomorph φ hφ).symm = ofDiffeomorph φ.symm
      (fun y ↦ (hφ (φ.symm y)).diffeomorph_symm (by simp)) := by
  ext y; change φ.toHomeomorph.symm y = φ.symm.toHomeomorph y
  rw [φ.coe_toHomeomorph_symm, φ.symm.coe_toHomeomorph]

/-! #### Riemannian Jacobian and Strict Borel Measurability -/

/-- The canonical Riemannian Jacobian determinant of $\gamma \in \Gamma(M)$, equal to
`(mfderiv I I γ x).toLinearMap.normDet` at all interior-to-interior points and extended by `0` on
the null closed set `I.boundary M ∪ γ ⁻¹' I.boundary M` so that `γ.jacobian` is strictly
Borel measurable on all of `M`. -/
@[expose] noncomputable def jacobian (γ : OrientedBiLipDiffeo o) (x : M) : ℝ := by
  classical
  exact if x ∈ I.boundary M ∨ γ x ∈ I.boundary M then 0
    else (mfderiv I I γ x).toLinearMap.normDet

lemma jacobian_def (γ : OrientedBiLipDiffeo o) (x : M) :
    γ.jacobian x = by
      classical
      exact if x ∈ I.boundary M ∨ γ x ∈ I.boundary M then 0
        else (mfderiv I I γ x).toLinearMap.normDet := rfl

lemma jacobian_of_notMem_boundary (γ : OrientedBiLipDiffeo o) {x : M}
    (hx : x ∉ I.boundary M) (hγx : γ x ∉ I.boundary M) :
    γ.jacobian x = (mfderiv I I γ x).toLinearMap.normDet := by
  rw [jacobian_def]; split_ifs with h
  · exact absurd h (not_or.2 ⟨hx, hγx⟩)
  · rfl

lemma jacobian_eq_normDet_of_boundaryless [I.Boundaryless] (γ : OrientedBiLipDiffeo o) (x : M) :
    γ.jacobian x = (mfderiv I I γ x).toLinearMap.normDet := by
  rw [jacobian_of_notMem_boundary] <;> simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

lemma jacobian_nonneg (γ : OrientedBiLipDiffeo o) (x : M) : 0 ≤ γ.jacobian x := by
  rw [jacobian_def]; split_ifs
  · exact le_rfl
  · exact LinearMap.normDet_nonneg _

lemma boundary_union_preimage_null (γ : OrientedBiLipDiffeo o) :
    TauCeti.riemannianVolume I M (I.boundary M ∪ γ ⁻¹' I.boundary M) = 0 := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hb : TauCeti.riemannianVolume I M (I.boundary M) = 0 :=
    (TauCeti.isNullSet_boundary (I := I) (M := M)).riemannianVolume_eq_zero
  exact measure_union_null hb (γ.measure_preimage_eq_zero hb)

lemma isClosed_boundary_union_preimage (γ : OrientedBiLipDiffeo o) :
    IsClosed (I.boundary M ∪ γ ⁻¹' I.boundary M) := by
  have hb : IsClosed (I.boundary M) :=
    I.isClosed_boundary (M := M) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  exact hb.union (hb.preimage γ.continuous)

lemma ae_notMem_boundary (γ : OrientedBiLipDiffeo o) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M, x ∉ I.boundary M ∧ γ x ∉ I.boundary M := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) γ.boundary_union_preimage_null
  by_contra h; exact hx ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩

/-- Almost everywhere, `γ.jacobian x` equals `(mfderiv I I γ x).toLinearMap.normDet`. -/
theorem ae_jacobian_eq_normDet (γ : OrientedBiLipDiffeo o) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      γ.jacobian x = (mfderiv I I γ x).toLinearMap.normDet := by
  filter_upwards [γ.ae_notMem_boundary] with x ⟨hx, hγx⟩
  exact γ.jacobian_of_notMem_boundary hx hγx

/-- Almost everywhere, `γ.jacobian x > 0`. -/
theorem ae_jacobian_pos (γ : OrientedBiLipDiffeo o) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M, 0 < γ.jacobian x := by
  filter_upwards [γ.ae_jacobian_eq_normDet, γ.ae_isOrientationPreservingAt] with x hJ hpres
  rw [hJ]
  obtain ⟨e, he, _⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o o γ x).1 hpres
  have hinj : Injective (mfderiv I I γ x).toLinearMap := by rw [← he]; exact e.injective
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    (Ne.symm fun h0 ↦ (LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h0)
      (LinearMap.ker_eq_bot.2 hinj))

end OrientedBiLipDiffeo

end OrientedBiLipDiffeo

section ChartNormDet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Algebraic chart identity for `LinearMap.normDet` between Riemannian tangent spaces: for any
linear map `D : TangentSpace I x →L[ℝ] TangentSpace I y` with `x ∈ (chartAt H α).source` and
`y ∈ (chartAt H β).source`, `D.normDet * chartVolumeDensity α x` equals the absolute determinant
of `D` in the chart frames times `chartVolumeDensity β y`. -/
private lemma normDet_mul_chartVolumeDensity_eq {α β x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source)
    (D : TangentSpace I x →L[ℝ] TangentSpace I y) :
    D.toLinearMap.normDet * TauCeti.chartVolumeDensity (I := I) α x =
      |(tangentCoordChange I y β y ∘L D ∘L tangentCoordChange I α x x : E →L[ℝ] E).det| *
        TauCeti.chartVolumeDensity (I := I) β y := by
  have hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hβ : y ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := Module.finBasis ℝ E
  let bα := (trivializationAt E (TangentSpace I) α).basisAt b hα
  let bβ := (trivializationAt E (TangentSpace I) β).basisAt b hβ
  let e₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
  let L : E →L[ℝ] E := tangentCoordChange I y β y ∘L D ∘L tangentCoordChange I α x x
  have hmat : LinearMap.toMatrix bα bβ D.toLinearMap = LinearMap.toMatrix b b L.toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, bα, bβ, Trivialization.basisAt, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
      ← Trivialization.symmL_apply (R := ℝ) _ hα,
      TangentBundle.symmL_trivializationAt_eq_core hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]
    rfl
  have hsq₁ : D.toLinearMap.normDet ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := I) α x).det =
      (LinearMap.BilinForm.toMatrix bα
        (LinearMap.BilinForm.comp (innerₗ (TangentSpace I y))
          D.toLinearMap D.toLinearMap)).det := by
    have hn : D.toLinearMap.normDet ^ 2 =
        (LinearMap.BilinForm.toMatrix e₀.toBasis
          (LinearMap.BilinForm.comp (innerₗ (TangentSpace I y))
            D.toLinearMap D.toLinearMap)).det := by
      have h := D.toLinearMap.normDet_sq_eq_det_gram e₀
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h
      refine h.trans (congrArg Matrix.det ?_)
      ext i j; simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
    have hgα : (Riemannian.Tensor.chartGramMatrix (I := I) α x).det =
        (e₀.toBasis.toMatrix bα).det ^ 2 := by
      have hid : (LinearMap.BilinForm.toMatrix e₀.toBasis
          (innerₗ (TangentSpace I x))).det = 1 := by
        have h1 : LinearMap.BilinForm.toMatrix e₀.toBasis
            (innerₗ (TangentSpace I x)) = 1 := by
          ext i j
          simp [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply,
            orthonormal_iff_ite.1 e₀.orthonormal]
        rw [h1, Matrix.det_one]
      rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix α hα,
        ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e₀.toBasis bα,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hid]
      ring
    rw [hn, hgα, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e₀.toBasis bα,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hsq₂ : (LinearMap.BilinForm.toMatrix bα
      (LinearMap.BilinForm.comp (innerₗ (TangentSpace I y))
        D.toLinearMap D.toLinearMap)).det =
      L.det ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := I) β y).det := by
    rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix β hβ,
      LinearMap.BilinForm.toMatrix_comp bβ bα, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, ContinuousLinearMap.det]
    ring
  have hsq : (D.toLinearMap.normDet * TauCeti.chartVolumeDensity (I := I) α x) ^ 2 =
      (|L.det| * TauCeti.chartVolumeDensity (I := I) β y) ^ 2 := by
    rw [mul_pow, mul_pow, TauCeti.chartVolumeDensity_sq, TauCeti.chartVolumeDensity_sq,
      sq_abs, hsq₁, hsq₂]
  exact (sq_eq_sq₀ (mul_nonneg (LinearMap.normDet_nonneg _)
      (TauCeti.chartVolumeDensity_nonneg _ _))
    (mul_nonneg (abs_nonneg _) (TauCeti.chartVolumeDensity_nonneg _ _))).1 hsq

end ChartNormDet

section OrientedBiLipDiffeo

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

namespace OrientedBiLipDiffeo

variable {o : TauCeti.Manifold.Orientation I M ι}

/-- At any interior-to-interior point in charts `α` and `β`, whether or not `γ` is differentiable
at `x`, `γ.jacobian x * chartVolumeDensity α x` equals the absolute coordinate Fréchet determinant
times `chartVolumeDensity β (γ x)`. -/
private lemma jacobian_mul_chartVolumeDensity_eq (γ : OrientedBiLipDiffeo o) {α β x : M}
    (hx : x ∈ (chartAt H α).source) (hγx : γ x ∈ (chartAt H β).source)
    (hx_int : x ∉ I.boundary M) (hγx_int : γ x ∉ I.boundary M) :
    γ.jacobian x * TauCeti.chartVolumeDensity (I := I) α x =
      |(fderiv ℝ (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) (extChartAt I α x)).det| *
        TauCeti.chartVolumeDensity (I := I) β (γ x) := by
  have hx' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hγx' : γ x ∈ (extChartAt I β).source := by rwa [extChartAt_source]
  have hi_x : I.IsInteriorPoint x := (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx_int
  have htarget_nhds : (extChartAt I α).target ∈ 𝓝 (extChartAt I α x) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint one_ne_zero α hx' hi_x
  have hrange_nhds : range I ∈ 𝓝 (extChartAt I α x) :=
    Filter.mem_of_superset htarget_nhds (extChartAt_target_subset_range α)
  rw [γ.jacobian_of_notMem_boundary hx_int hγx_int]
  by_cases hmd : MDifferentiableAt I I γ x
  · rw [normDet_mul_chartVolumeDensity_eq hx hγx (mfderiv I I γ x),
      ← hmd.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx' hγx',
      fderivWithin_of_mem_nhds hrange_nhds]
  · have hnd : ¬ DifferentiableAt ℝ (extChartAt I β ∘ γ ∘ (extChartAt I α).symm)
        (extChartAt I α x) := fun hd ↦ hmd <| by
      rw [mdifferentiableAt_iff_of_mem_source hx hγx]
      exact ⟨γ.continuous.continuousAt, hd.differentiableWithinAt⟩
    have hfinE : Module.finrank ℝ E ≠ 0 := fun hfin ↦ hnd <| by
      have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).1 hfin
      have heq : (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) =
          fun _ ↦ (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) (extChartAt I α x) := by
        funext y; rw [Subsingleton.elim y (extChartAt I α x)]
      rw [heq]; exact differentiableAt_const _
    have hfinT : Module.finrank ℝ (TangentSpace I x) ≠ 0 := by
      have hbx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source H x
      have e := (trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x hbx
      rwa [e.finrank_eq]
    rw [mfderiv_zero_of_not_mdifferentiableAt hmd, fderiv_zero_of_not_differentiableAt hnd,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.normDet_zero, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero,
      zero_pow hfinT, zero_pow hfinE, abs_zero, zero_mul, zero_mul]

/-- The Riemannian Jacobian `γ.jacobian` is strictly Borel measurable on all of `M`. -/
theorem measurable_jacobian (γ : OrientedBiLipDiffeo o) : Measurable γ.jacobian := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  let B := I.boundary M ∪ γ ⁻¹' I.boundary M
  have hB_closed : IsClosed B := γ.isClosed_boundary_union_preimage
  let U (p : M × M) : Set M := (chartAt H p.1).source ∩ γ ⁻¹' (chartAt H p.2).source ∩ Bᶜ
  have hU_open (p : M × M) : IsOpen (U p) :=
    ((chartAt H p.1).open_source.inter ((chartAt H p.2).open_source.preimage γ.continuous)).inter
      hB_closed.isOpen_compl
  have hU_meas_on (p : M × M) : Measurable (γ.jacobian ∘ ((↑) : U p → M)) := by
    let g : E → E := extChartAt I p.2 ∘ γ ∘ (extChartAt I p.1).symm
    have hdet_meas : Measurable (fun z : E ↦ |(fderiv ℝ g z).det|) := by
      let b := Module.finBasis ℝ E
      have hcont : Continuous (fun L : E →L[ℝ] E ↦ |L.det|) := by
        have heq : (fun L : E →L[ℝ] E ↦ |L.det|) =
            fun L ↦ |(LinearMap.toMatrix b b L.toLinearMap).det| := by
          funext L; rw [ContinuousLinearMap.det, LinearMap.det_toMatrix]
        rw [heq]
        refine continuous_abs.comp (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))
        simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
        exact (b.coord i).continuous_of_finiteDimensional.comp
          (continuous_id.clm_apply continuous_const)
      exact hcont.measurable.comp (measurable_fderiv ℝ g)
    have hext_cont : Continuous (fun u : U p ↦ extChartAt I p.1 (u : M)) :=
      (continuousOn_extChartAt p.1).comp_continuous continuous_subtype_val fun u ↦ by
        rw [extChartAt_source]; exact u.2.1.1
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have hρ₁ : Continuous (fun u : U p ↦ TauCeti.chartVolumeDensity (I := I) p.1 (u : M)) :=
      (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) p.1).continuousOn.comp_continuous
        continuous_subtype_val fun u ↦ by
          rw [TangentBundle.trivializationAt_baseSet]; exact u.2.1.1
    have hρ₂ : Continuous (fun u : U p ↦ TauCeti.chartVolumeDensity (I := I) p.2 (γ (u : M))) :=
      (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) p.2).continuousOn.comp_continuous
        (γ.continuous.comp continuous_subtype_val) fun u ↦ by
          rw [TangentBundle.trivializationAt_baseSet]; exact u.2.1.2
    have hfn : γ.jacobian ∘ ((↑) : U p → M) = fun u : U p ↦
        (|(fderiv ℝ g (extChartAt I p.1 (u : M))).det| *
          TauCeti.chartVolumeDensity (I := I) p.2 (γ (u : M))) /
          TauCeti.chartVolumeDensity (I := I) p.1 (u : M) := by
      funext u
      have hu₁ : (u : M) ∉ I.boundary M := fun h ↦ u.2.2 (Or.inl h)
      have hu₂ : γ (u : M) ∉ I.boundary M := fun h ↦ u.2.2 (Or.inr h)
      have hpos : (TauCeti.chartVolumeDensity (I := I) p.1 (u : M)) ≠ 0 :=
        (TauCeti.chartVolumeDensity_pos (I := I) p.1
          (by rw [TangentBundle.trivializationAt_baseSet]; exact u.2.1.1)).ne'
      rw [Function.comp_apply, eq_div_iff hpos,
        γ.jacobian_mul_chartVolumeDensity_eq u.2.1.1 u.2.1.2 hu₁ hu₂]
    rw [hfn]
    exact ((hdet_meas.comp hext_cont.measurable).mul hρ₂.measurable).div hρ₁.measurable
  intro s hs
  have hsplit : γ.jacobian ⁻¹' s =
      (B ∩ γ.jacobian ⁻¹' s) ∪ ⋃ p ∈ t ×ˢ t, U p ∩ γ.jacobian ⁻¹' s := by
    ext x; constructor
    · intro hxs
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, hxs⟩
      · obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x)
        obtain ⟨β, hβ, hγxβ⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ (γ x))
        exact Or.inr (mem_iUnion₂.2 ⟨(α, β), ⟨hα, hβ⟩, ⟨⟨hxα, hγxβ⟩, hxB⟩, hxs⟩)
    · rintro (⟨_, hxs⟩ | hxU)
      · exact hxs
      · obtain ⟨_, _, _, hxs⟩ := mem_iUnion₂.1 hxU
        exact hxs
  rw [hsplit]
  refine MeasurableSet.union ?_ (MeasurableSet.biUnion (ht.prod ht) fun p _ ↦ ?_)
  · by_cases h0 : (0 : ℝ) ∈ s
    · convert hB_closed.measurableSet using 1
      ext x; refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
      simpa [jacobian_def, show x ∈ I.boundary M ∨ γ x ∈ I.boundary M from hx] using h0
    · convert MeasurableSet.empty using 1
      ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hx
      simpa [jacobian_def, show x ∈ I.boundary M ∨ γ x ∈ I.boundary M from hx] using h0
  · have hemb : MeasurableEmbedding ((↑) : U p → M) :=
      MeasurableEmbedding.subtype_coe (hU_open p).measurableSet
    have himg : U p ∩ γ.jacobian ⁻¹' s = ((↑) : U p → M) '' ((γ.jacobian ∘ (↑)) ⁻¹' s) := by
      ext x; simp [and_comm]
    rw [himg]
    exact hemb.measurableSet_image.2 (hU_meas_on p hs)

/-! #### Global Bi-Lipschitz Change-of-Variables Formulas -/

/-- Coordinatewise McShane Lipschitz extension on `EuclideanSpace ℝ (Fin d)`. -/
private lemma exists_lipschitzWith_eqOn_euclidean {d : ℕ} {K : ℝ≥0}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : LipschitzOnWith K g s) :
    ∃ (K' : ℝ≥0) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      LipschitzWith K' G ∧ EqOn G g s := by
  have hcoord : ∀ i : Fin d, ∃ G_i : EuclideanSpace ℝ (Fin d) → ℝ,
      LipschitzWith K G_i ∧ EqOn G_i (fun x ↦ g x i) s := fun i ↦ by
    have hproj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, WithLp.ofLp_sub] using PiLp.norm_apply_le (x - y) i
    obtain ⟨G_i, hLip_i, hEq_i⟩ := (hproj.comp_lipschitzOnWith hg).extend_real
    exact ⟨G_i, by simpa using hLip_i, fun x hx ↦ (hEq_i hx).symm⟩
  choose G_i hLip_i hEq_i using hcoord
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ G_i i x)
  have hG_lip : LipschitzWith (∑ _i : Fin d, K) G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc dist (G x) (G y)
        = ‖G x - G y‖ := dist_eq_norm _ _
      _ = ‖∑ i : Fin d, (G_i i x - G_i i y) • EuclideanSpace.single i (1 : ℝ)‖ := by
          congr 1; ext j
          change (G x j) - (G y j) =
            (WithLp.ofLp (∑ i : Fin d, (G_i i x - G_i i y) • EuclideanSpace.single i (1 : ℝ))) j
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp only [G, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ i : Fin d, ‖(G_i i x - G_i i y) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, dist (G_i i x) (G_i i y) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, Real.dist_eq]
      _ ≤ ∑ _i : Fin d, (K : ℝ) * dist x y :=
          Finset.sum_le_sum fun i _ ↦ (hLip_i i).dist_le_mul x y
      _ = ↑(∑ _i : Fin d, K) * dist x y := by push_cast; simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨∑ _i : Fin d, K, G, hG_lip, fun x hx ↦ ?_⟩
  ext i; exact hEq_i i hx

section ChangeOfVariables

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- Local bi-Lipschitz change of variables on a measurable subset `s` of an interior chart piece
where the coordinate expression of `γ` is Lipschitz. -/
private lemma setLIntegral_jacobian_eq_of_lipschitz_piece (γ : OrientedBiLipDiffeo o)
    {α β : M} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_sub : (extChartAt I α).symm '' Ω ⊆
      (chartAt H α).source ∩ γ ⁻¹' (chartAt H β).source ∩
        (I.boundary M ∪ γ ⁻¹' I.boundary M)ᶜ)
    {K : ℝ≥0} (hLip : LipschitzOnWith K (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) Ω)
    {s : Set M} (hs : MeasurableSet s)
    (hs_sub : s ⊆ (extChartAt I α).source ∩ extChartAt I α ⁻¹' Ω) :
    ∫⁻ x in s, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M =
      TauCeti.riemannianVolume I M (γ '' s) := by
  let E₂ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let bE := Module.finBasis ℝ E
  let b₂ := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let A : E ≃L[ℝ] E₂ :=
    (bE.equiv b₂.toBasis (Equiv.refl (Fin (Module.finrank ℝ E)))).toContinuousLinearEquiv
  have hAb : bE.map A.toLinearEquiv = b₂.toBasis := by ext i j; simp [A]
  have hvol_b₂ : b₂.toBasis.addHaar = (volume : Measure E₂) := by
    rw [b₂.toBasis.volume_eq_smul_addHaar]
    have hg : Matrix.gram ℝ b₂.toBasis = 1 := by
      ext i j; simp [Matrix.gram_apply, Matrix.one_apply, orthonormal_iff_ite.1 b₂.orthonormal]
    rw [hg, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one, one_smul]
  have hmap_A : Measure.map A bE.addHaar = (volume : Measure E₂) := by
    rw [Module.Basis.map_addHaar, hAb, hvol_b₂]
  have hA_emb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  let g : E → E := extChartAt I β ∘ γ ∘ (extChartAt I α).symm
  let g₂ : E₂ → E₂ := A ∘ g ∘ A.symm
  have hg₂_lip : LipschitzOnWith (‖(A : E →L[ℝ] E₂)‖₊ * (K * ‖(A.symm : E₂ →L[ℝ] E)‖₊))
      g₂ (A '' Ω) := by
    refine (A : E →L[ℝ] E₂).lipschitzWith.comp_lipschitzOnWith
      (hLip.comp (A.symm : E₂ →L[ℝ] E).lipschitzWith.lipschitzOnWith ?_)
    rintro _ ⟨z, hz, rfl⟩; simpa using hz
  obtain ⟨K', G₂, hG₂_lip, hG₂_eq⟩ := exists_lipschitzWith_eqOn_euclidean hg₂_lip
  have hAΩ_open : IsOpen (A '' Ω) := A.toHomeomorph.isOpenMap Ω hΩ_open
  have hfderiv_G₂ : ∀ z ∈ Ω, (fderiv ℝ G₂ (A z)).toLinearMap.normDet = |(fderiv ℝ g z).det| := by
    intro z hz
    have hEq_nhds : G₂ =ᶠ[𝓝 (A z)] g₂ :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨A '' Ω, hAΩ_open.mem_nhds ⟨z, hz, rfl⟩, hG₂_eq⟩
    rw [hEq_nhds.fderiv_eq, LinearMap.normDet_eq_abs_det]
    by_cases hdg : DifferentiableAt ℝ g z
    · have h1 : HasFDerivAt g (fderiv ℝ g z) (A.symm (A z)) := by simpa using hdg.hasFDerivAt
      have hdg₂ : HasFDerivAt g₂
          ((A : E →L[ℝ] E₂) ∘L fderiv ℝ g z ∘L (A.symm : E₂ →L[ℝ] E)) (A z) :=
        A.hasFDerivAt.comp (A z) (h1.comp (A z) A.symm.hasFDerivAt)
      rw [hdg₂.fderiv, ContinuousLinearMap.det]
      change |LinearMap.det ((A.toLinearEquiv : E →ₗ[ℝ] E₂) ∘ₗ
        (fderiv ℝ g z).toLinearMap ∘ₗ (A.toLinearEquiv.symm : E₂ →ₗ[ℝ] E))| = _
      exact congrArg abs (LinearMap.det_conj (fderiv ℝ g z).toLinearMap A.toLinearEquiv)
    · have hndg₂ : ¬ DifferentiableAt ℝ g₂ (A z) := fun hd₂ ↦ hdg <| by
        have hcomp : g = A.symm ∘ g₂ ∘ A := by funext v; simp [g₂]
        rw [hcomp]; exact A.symm.differentiableAt.comp z (hd₂.comp z A.differentiableAt)
      simp [fderiv_zero_of_not_differentiableAt hdg, fderiv_zero_of_not_differentiableAt hndg₂,
        ContinuousLinearMap.det]
  have hs_chart : s ⊆ (chartAt H α).source := fun _ hx ↦ by
    simpa only [extChartAt_source] using (hs_sub hx).1
  have hγs_chart : γ '' s ⊆ (chartAt H β).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΩ_sub ⟨extChartAt I α x, (hs_sub hx).2, (extChartAt I α).left_inv (hs_sub hx).1⟩).1.2
  have hγs_meas : MeasurableSet (γ '' s) := γ.measurableEmbedding.measurableSet_image.2 hs
  let S := extChartAt I α '' s
  have hS_meas : MeasurableSet S := by
    have hemb := TauCeti.measurableEmbedding_extChartAt_restrict (I := I) α
    have himg : (extChartAt I α).source.domRestrict (extChartAt I α) '' ((↑) ⁻¹' s) = S := by
      ext z; simp only [mem_image, mem_preimage, Set.domRestrict_apply, Subtype.exists]
      exact ⟨fun ⟨x, _, hxs, hzx⟩ ↦ ⟨x, hxs, hzx⟩,
        fun ⟨x, hxs, hzx⟩ ↦ ⟨x, (hs_sub hxs).1, hxs, hzx⟩⟩
    rw [← himg]
    exact hemb.measurableSet_image.2 (hs.preimage measurable_subtype_coe)
  have hAS_meas : MeasurableSet (A '' S) := hA_emb.measurableSet_image.2 hS_meas
  have hG₂_inj : InjOn G₂ (A '' S) := by
    rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩ hEq
    rw [hG₂_eq ⟨_, (hs_sub hx₁).2, rfl⟩, hG₂_eq ⟨_, (hs_sub hx₂).2, rfl⟩] at hEq
    have hg_eq : g (extChartAt I α x₁) = g (extChartAt I α x₂) := by
      simpa [g₂] using congrArg A.symm hEq
    simp only [g, Function.comp_apply, (extChartAt I α).left_inv (hs_sub hx₁).1,
      (extChartAt I α).left_inv (hs_sub hx₂).1] at hg_eq
    have hγx₁ : γ x₁ ∈ (extChartAt I β).source := by
      rw [extChartAt_source]; exact hγs_chart ⟨x₁, hx₁, rfl⟩
    have hγx₂ : γ x₂ ∈ (extChartAt I β).source := by
      rw [extChartAt_source]; exact hγs_chart ⟨x₂, hx₂, rfl⟩
    rw [γ.injective ((extChartAt I β).injOn hγx₁ hγx₂ hg_eq)]
  have hG₂_img : G₂ '' (A '' S) = A '' (extChartAt I β '' (γ '' s)) := by
    ext w; constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      rw [hG₂_eq ⟨_, (hs_sub hx).2, rfl⟩]
      refine ⟨extChartAt I β (γ x), ⟨γ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      simp only [g₂, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
        (extChartAt I α).left_inv (hs_sub hx).1]
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨A (extChartAt I α x), ⟨extChartAt I α x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [hG₂_eq ⟨_, (hs_sub hx).2, rfl⟩]
      simp only [g₂, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
        (extChartAt I α).left_inv (hs_sub hx).1]
  have harea := hG₂_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul hAS_meas hG₂_inj
    (fun w ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β
      ((extChartAt I β).symm (A.symm w))))
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hG₂_img] at harea
  calc ∫⁻ x in s, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M
      = ∫⁻ z in S,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm z)) *
            ENNReal.ofReal (γ.jacobian ((extChartAt I α).symm z)) ∂bE.addHaar :=
        TauCeti.setLIntegral_riemannianVolume_of_subset hs_chart hs _
    _ = ∫⁻ z in S, ENNReal.ofReal ((fderiv ℝ G₂ (A z)).toLinearMap.normDet) *
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β
            ((extChartAt I β).symm (A.symm (G₂ (A z))))) ∂bE.addHaar := by
        refine setLIntegral_congr_fun hS_meas fun z hz ↦ ?_
        obtain ⟨x, hx, rfl⟩ := hz
        have hzΩ : extChartAt I α x ∈ Ω := (hs_sub hx).2
        have hx_src : x ∈ (extChartAt I α).source := (hs_sub hx).1
        have hmem := hΩ_sub ⟨extChartAt I α x, hzΩ, (extChartAt I α).left_inv hx_src⟩
        have hx_int : x ∉ I.boundary M := fun hb ↦ hmem.2 (Or.inl hb)
        have hγx_int : γ x ∉ I.boundary M := fun hb ↦ hmem.2 (Or.inr hb)
        have hγx_src : γ x ∈ (extChartAt I β).source := by
          rw [extChartAt_source]; exact hmem.1.2
        have hG₂_val : A.symm (G₂ (A (extChartAt I α x))) = extChartAt I β (γ x) := by
          rw [hG₂_eq ⟨_, hzΩ, rfl⟩]
          simp only [g₂, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
            (extChartAt I α).left_inv hx_src]
        rw [(extChartAt I α).left_inv hx_src, hG₂_val, (extChartAt I β).left_inv hγx_src,
          ← ENNReal.ofReal_mul (TauCeti.chartVolumeDensity_nonneg _ _), mul_comm,
          γ.jacobian_mul_chartVolumeDensity_eq hmem.1.1 hmem.1.2 hx_int hγx_int,
          ENNReal.ofReal_mul (abs_nonneg _), hfderiv_G₂ _ hzΩ]
    _ = ∫⁻ w in A '' S, ENNReal.ofReal (fderiv ℝ G₂ w).normDet *
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β
            ((extChartAt I β).symm (A.symm (G₂ w)))) ∂(volume : Measure E₂) := by
        rw [← hmap_A, hA_emb.restrict_map, hA_emb.lintegral_map, preimage_image_eq _ A.injective]
    _ = ∫⁻ w in A '' (extChartAt I β '' (γ '' s)),
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β
            ((extChartAt I β).symm (A.symm w))) ∂(volume : Measure E₂) := harea.symm
    _ = ∫⁻ z in extChartAt I β '' (γ '' s),
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β ((extChartAt I β).symm z)) *
            (fun _ : M ↦ (1 : ℝ≥0∞)) ((extChartAt I β).symm z) ∂bE.addHaar := by
        rw [← hmap_A, hA_emb.restrict_map, hA_emb.lintegral_map, preimage_image_eq _ A.injective]
        simp only [ContinuousLinearEquiv.symm_apply_apply, mul_one]
    _ = ∫⁻ _y in γ '' s, 1 ∂TauCeti.riemannianVolume I M :=
        (TauCeti.setLIntegral_riemannianVolume_of_subset hγs_chart hγs_meas
          (fun _ : M ↦ (1 : ℝ≥0∞))).symm
    _ = TauCeti.riemannianVolume I M (γ '' s) := by simp

end ChangeOfVariables

/-- **Measure-level bi-Lipschitz change of variables**: pushing forward `riemannianVolume I M`
weighted by `γ.jacobian` along `γ ∈ OrientedBiLipDiffeo o` yields `riemannianVolume I M`. -/
theorem map_withDensity_jacobian (γ : OrientedBiLipDiffeo o) :
    Measure.map γ
      ((TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (γ.jacobian x))) =
      TauCeti.riemannianVolume I M := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  let B := I.boundary M ∪ γ ⁻¹' I.boundary M
  have hB_closed : IsClosed B := γ.isClosed_boundary_union_preimage
  have hB_null : TauCeti.riemannianVolume I M B = 0 := γ.boundary_union_preimage_null
  have hγB_null : TauCeti.riemannianVolume I M (γ '' B) = 0 := γ.measure_image_eq_zero hB_null
  have h_chart_pair : ∀ (α β : M) (u : Set M), MeasurableSet u →
      u ⊆ (chartAt H α).source ∩ γ ⁻¹' (chartAt H β).source ∩ Bᶜ →
      ∫⁻ x in u, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M =
        TauCeti.riemannianVolume I M (γ '' u) := by
    intro α β u hu hu_sub
    let W := (chartAt H α).source ∩ γ ⁻¹' (chartAt H β).source ∩ Bᶜ
    have hW_open : IsOpen W :=
      ((chartAt H α).open_source.inter ((chartAt H β).open_source.preimage γ.continuous)).inter
        hB_closed.isOpen_compl
    let U := extChartAt I α '' W
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxW, rfl⟩
      have hx' : x ∈ (extChartAt I α).source := by rw [extChartAt_source]; exact hxW.1.1
      have hi_x : I.IsInteriorPoint x :=
        (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb ↦ hxW.2 (Or.inl hb)
      have h_rng : range I ∈ 𝓝 (extChartAt I α x) := Filter.mem_of_superset
        (TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint one_ne_zero α hx'
          hi_x) (extChartAt_target_subset_range α)
      have hnhdsW : U ∈ 𝓝[range I] (extChartAt I α x) := by
        rw [← map_extChartAt_nhds' hx']; exact Filter.image_mem_map (hW_open.mem_nhds hxW)
      rwa [nhdsWithin_eq_nhds.2 h_rng] at hnhdsW
    have hloc : LocallyLipschitzOn U (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) :=
      (γ.locallyLipschitz_toFun.locallyLipschitzOn_extChartAt α β).mono
        (image_mono inter_subset_left)
    have hball : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
        ∃ K, LipschitzOnWith K (extChartAt I β ∘ γ ∘ (extChartAt I α).symm) V := by
      intro z hz
      obtain ⟨K, s₀, hs₀, hK⟩ := hloc hz
      rw [nhdsWithin_eq_nhds.2 (hU_open.mem_nhds hz)] at hs₀
      obtain ⟨V₀, hV₀_sub, hV₀_open, hzV₀⟩ := _root_.mem_nhds_iff.1 hs₀
      exact ⟨V₀ ∩ U, hV₀_open.inter hU_open, ⟨hzV₀, hz⟩, inter_subset_right,
        K, hK.mono (inter_subset_left.trans hV₀_sub)⟩
    choose! V hV_open hzV hVU K hLipV using hball
    obtain ⟨c, hcs, hc_cnt, hcovU⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := V) fun z hz ↦ nhdsWithin_le_nhds ((hV_open z hz).mem_nhds (hzV z hz))
    let enc_c : Encodable c := hc_cnt.toEncodable
    let Q : ℕ → Set M := fun n ↦
      match @Encodable.decode₂ c enc_c n with
      | some i => (extChartAt I α).source ∩ extChartAt I α ⁻¹' V i.1
      | none => ∅
    have hQ_meas (n : ℕ) : MeasurableSet (Q n) := by
      dsimp only [Q]; cases @Encodable.decode₂ c enc_c n with
      | none => exact MeasurableSet.empty
      | some i => exact (isOpen_extChartAt_preimage' α (hV_open i.1 (hcs i.2))).measurableSet
    let P : ℕ → Set M := disjointed Q
    have hP_meas (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed hQ_meas n
    have hP_disj : Pairwise (Disjoint on P) := disjoint_disjointed Q
    have hu_eq : u = ⋃ n : ℕ, u ∩ P n := by
      have hsubQ : u ⊆ ⋃ n : ℕ, Q n := fun x hxu ↦ by
        have hxW := hu_sub hxu
        obtain ⟨z, hzc, hxz⟩ := mem_iUnion₂.1 (hcovU ⟨x, hxW, rfl⟩)
        refine mem_iUnion.2 ⟨@Encodable.encode c enc_c ⟨z, hzc⟩, ?_⟩
        simp only [Q, @Encodable.decode₂_encode c enc_c ⟨z, hzc⟩]
        exact ⟨by rw [extChartAt_source]; exact hxW.1.1, hxz⟩
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hsubQ]
    have hγP_disj : Pairwise (Disjoint on fun n : ℕ ↦ γ '' (u ∩ P n)) := fun i j hij ↦
      Disjoint.image ((hP_disj hij).mono inter_subset_right inter_subset_right)
        γ.injective.injOn (subset_univ _) (subset_univ _)
    have hγu_eq : γ '' u = ⋃ n : ℕ, γ '' (u ∩ P n) := by
      conv_lhs => rw [hu_eq]
      rw [image_iUnion]
    rw [hγu_eq, measure_iUnion hγP_disj fun n ↦
        γ.measurableEmbedding.measurableSet_image.2 (hu.inter (hP_meas n))]
    conv_lhs => rw [hu_eq]
    rw [lintegral_iUnion (fun n ↦ hu.inter (hP_meas n))
        (fun i j hij ↦ (hP_disj hij).mono inter_subset_right inter_subset_right)]
    refine tsum_congr fun n ↦ ?_
    have hsub_n : u ∩ P n ⊆ Q n := inter_subset_right.trans (disjointed_subset Q n)
    dsimp only [Q] at hsub_n
    cases hdec : @Encodable.decode₂ c enc_c n with
    | none =>
      rw [hdec, subset_empty_iff] at hsub_n
      simp [hsub_n]
    | some i =>
      rw [hdec] at hsub_n
      have hVi_sub : (extChartAt I α).symm '' V i.1 ⊆ W := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨y, hyW, rfl⟩ := hVU i.1 (hcs i.2) hz
        rwa [(extChartAt I α).left_inv (by rw [extChartAt_source]; exact hyW.1.1)]
      exact γ.setLIntegral_jacobian_eq_of_lipschitz_piece (hV_open i.1 (hcs i.2)) hVi_sub
        (hLipV i.1 (hcs i.2)) (hu.inter (hP_meas n)) hsub_n
  let enc_t : Encodable (t ×ˢ t : Set (M × M)) := (ht.prod ht).toEncodable
  let Wp : ℕ → Set M := fun n ↦
    match @Encodable.decode₂ _ enc_t n with
    | some p => (chartAt H p.1.1).source ∩ γ ⁻¹' (chartAt H p.1.2).source ∩ Bᶜ
    | none => ∅
  have hWp_meas (n : ℕ) : MeasurableSet (Wp n) := by
    dsimp only [Wp]; cases @Encodable.decode₂ _ enc_t n with
    | none => exact MeasurableSet.empty
    | some p =>
      exact (((chartAt H p.1.1).open_source.inter
        ((chartAt H p.1.2).open_source.preimage γ.continuous)).inter
        hB_closed.isOpen_compl).measurableSet
  let Pp : ℕ → Set M := disjointed Wp
  have hPp_meas (n : ℕ) : MeasurableSet (Pp n) := MeasurableSet.disjointed hWp_meas n
  have hPp_disj : Pairwise (Disjoint on Pp) := disjoint_disjointed Wp
  have hBc_eq : Bᶜ = ⋃ n : ℕ, Pp n := by
    rw [iUnion_disjointed]
    ext x; refine ⟨fun hxB ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x)
      obtain ⟨β, hβ, hγxβ⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ (γ x))
      refine mem_iUnion.2 ⟨@Encodable.encode _ enc_t ⟨(α, β), ⟨hα, hβ⟩⟩, ?_⟩
      simp only [Wp, @Encodable.decode₂_encode _ enc_t ⟨(α, β), ⟨hα, hβ⟩⟩]
      exact ⟨⟨hxα, hγxβ⟩, hxB⟩
    · obtain ⟨n, hxn⟩ := mem_iUnion.1 hx
      dsimp only [Wp] at hxn
      cases hdec : @Encodable.decode₂ _ enc_t n <;> rw [hdec] at hxn
      · exact False.elim hxn
      · exact hxn.2
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply γ.measurable hs, withDensity_apply _ (hs.preimage γ.measurable)]
  let u := γ ⁻¹' s
  have hu_meas : MeasurableSet u := hs.preimage γ.measurable
  have huB_zero :
      ∫⁻ x in u ∩ B, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M = 0 := by
    rw [Measure.restrict_zero_set (measure_mono_null inter_subset_right hB_null),
      lintegral_zero_measure]
  have hγuB_zero : TauCeti.riemannianVolume I M (γ '' (u ∩ B)) = 0 :=
    measure_mono_null (image_mono inter_subset_right) hγB_null
  have hu_split : ∫⁻ x in u, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in u ∩ Bᶜ, ENNReal.ofReal (γ.jacobian x) ∂TauCeti.riemannianVolume I M := by
    have h := lintegral_inter_add_sdiff (f := fun x ↦ ENNReal.ofReal (γ.jacobian x))
      (μ := TauCeti.riemannianVolume I M) u hB_closed.measurableSet
    rw [huB_zero, zero_add] at h
    exact h.symm
  have hs_split : TauCeti.riemannianVolume I M s =
      TauCeti.riemannianVolume I M (γ '' (u ∩ Bᶜ)) := by
    rw [← image_preimage_eq s γ.surjective]
    have hunion : γ '' u = γ '' (u ∩ B) ∪ γ '' (u ∩ Bᶜ) := by
      rw [← image_union, inter_union_compl]
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hγuB_zero, zero_add]))
      (measure_mono subset_union_right)
  rw [hu_split, hs_split]
  have huBc_eq : u ∩ Bᶜ = ⋃ n : ℕ, u ∩ Pp n := by rw [hBc_eq, inter_iUnion]
  have hγPp_disj : Pairwise (Disjoint on fun n : ℕ ↦ γ '' (u ∩ Pp n)) := fun p q hpq ↦
    Disjoint.image ((hPp_disj hpq).mono inter_subset_right inter_subset_right)
      γ.injective.injOn (subset_univ _) (subset_univ _)
  rw [huBc_eq, image_iUnion,
    lintegral_iUnion (fun n ↦ hu_meas.inter (hPp_meas n))
      (fun p q hpq ↦ (hPp_disj hpq).mono inter_subset_right inter_subset_right),
    measure_iUnion hγPp_disj
      (fun n ↦ γ.measurableEmbedding.measurableSet_image.2 (hu_meas.inter (hPp_meas n)))]
  refine tsum_congr fun n ↦ ?_
  have hsub_n : u ∩ Pp n ⊆ Wp n := inter_subset_right.trans (disjointed_subset Wp n)
  dsimp only [Wp] at hsub_n
  cases hdec : @Encodable.decode₂ _ enc_t n with
  | none => rw [hdec, subset_empty_iff] at hsub_n; simp [hsub_n]
  | some p =>
    rw [hdec] at hsub_n
    exact h_chart_pair p.1.1 p.1.2 (u ∩ Pp n) (hu_meas.inter (hPp_meas n)) hsub_n

/-- **Lebesgue integral change-of-variables formula** for `γ ∈ OrientedBiLipDiffeo o`: holds for
every nonnegative extended-real function `φ : M → ℝ≥0∞` (even without measurability of
`φ`). -/
theorem lintegral_jacobian_mul_comp (γ : OrientedBiLipDiffeo o) (φ : M → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (γ.jacobian x) * φ (γ x) ∂TauCeti.riemannianVolume I M =
      ∫⁻ y, φ y ∂TauCeti.riemannianVolume I M := by
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal (γ.jacobian x)) :=
    ENNReal.measurable_ofReal.comp γ.measurable_jacobian
  calc ∫⁻ x, ENNReal.ofReal (γ.jacobian x) * φ (γ x) ∂TauCeti.riemannianVolume I M
      = ∫⁻ x, ((fun x ↦ ENNReal.ofReal (γ.jacobian x)) * (fun x ↦ φ (γ x))) x
          ∂TauCeti.riemannianVolume I M := by simp only [Pi.mul_apply]
    _ = ∫⁻ x, φ (γ x) ∂(TauCeti.riemannianVolume I M).withDensity
          (fun x ↦ ENNReal.ofReal (γ.jacobian x)) :=
        (lintegral_withDensity_eq_lintegral_mul_non_measurable
          (TauCeti.riemannianVolume I M) hJ_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ φ (γ x))).symm
    _ = ∫⁻ y, φ y ∂Measure.map γ
          ((TauCeti.riemannianVolume I M).withDensity
            (fun x ↦ ENNReal.ofReal (γ.jacobian x))) :=
        (γ.measurableEmbedding.lintegral_map φ).symm
    _ = ∫⁻ y, φ y ∂TauCeti.riemannianVolume I M := by rw [γ.map_withDensity_jacobian]

/-- Integrability equivalence under bi-Lipschitz change of variables. -/
theorem integrable_jacobian_smul_comp_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : OrientedBiLipDiffeo o) (F : M → V) :
    Integrable (fun x ↦ γ.jacobian x • F (γ x)) (TauCeti.riemannianVolume I M) ↔
      Integrable F (TauCeti.riemannianVolume I M) := by
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal (γ.jacobian x)) :=
    ENNReal.measurable_ofReal.comp γ.measurable_jacobian
  have hwd : Integrable (F ∘ γ)
      ((TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (γ.jacobian x))) ↔
      Integrable (fun x ↦ γ.jacobian x • F (γ x)) (TauCeti.riemannianVolume I M) := by
    rw [integrable_withDensity_iff_integrable_smul' hJ_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (γ.jacobian_nonneg x)]
  rw [← hwd, ← γ.measurableEmbedding.integrable_map_iff, γ.map_withDensity_jacobian]

/-- **Bochner integral change-of-variables formula** for `γ ∈ OrientedBiLipDiffeo o`. -/
theorem integral_jacobian_smul_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : OrientedBiLipDiffeo o) (F : M → V) :
    ∫ x, γ.jacobian x • F (γ x) ∂TauCeti.riemannianVolume I M =
      ∫ y, F y ∂TauCeti.riemannianVolume I M := by
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal (γ.jacobian x)) :=
    ENNReal.measurable_ofReal.comp γ.measurable_jacobian
  calc ∫ x, γ.jacobian x • F (γ x) ∂TauCeti.riemannianVolume I M
      = ∫ x, (ENNReal.ofReal (γ.jacobian x)).toReal • F (γ x)
          ∂TauCeti.riemannianVolume I M := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (γ.jacobian_nonneg x)]
    _ = ∫ x, F (γ x) ∂(TauCeti.riemannianVolume I M).withDensity
          (fun x ↦ ENNReal.ofReal (γ.jacobian x)) :=
        (integral_withDensity_eq_integral_toReal_smul hJ_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _).symm
    _ = ∫ y, F y ∂Measure.map γ ((TauCeti.riemannianVolume I M).withDensity
          (fun x ↦ ENNReal.ofReal (γ.jacobian x))) :=
        (γ.measurableEmbedding.integral_map F).symm
    _ = ∫ y, F y ∂TauCeti.riemannianVolume I M := by rw [γ.map_withDensity_jacobian]

/-- Real-valued Bochner integral change-of-variables formula for `γ ∈ OrientedBiLipDiffeo o`. -/
theorem integral_jacobian_mul_comp (γ : OrientedBiLipDiffeo o) (f : M → ℝ) :
    ∫ x, γ.jacobian x * f (γ x) ∂TauCeti.riemannianVolume I M =
      ∫ y, f y ∂TauCeti.riemannianVolume I M := by
  simpa only [smul_eq_mul] using γ.integral_jacobian_smul_comp f

end OrientedBiLipDiffeo

end OrientedBiLipDiffeo

/-! ### 3. Isometric Right Half-Density Action on `ConeL2` -/

section ConeAct

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
  [PseudoMetricSpace N]

/-- The right half-density action $(q, \gamma) \mapsto (q \circ \gamma) \sqrt{\det D\gamma}$ of
`Manifold.OrientedBiLipDiffeo o` on `MeasureTheory.ConeL2 (TauCeti.riemannianVolume I M)`. -/
@[expose] def coneAct (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) : ConeL2 (N := N) (TauCeti.riemannianVolume I M) where
  toFun x := Metric.coneScale (Real.sqrt (γ.jacobian x)) (q (γ x))
  measurable_toFun := by
    let : MeasurableSpace (MetricCone N) := MetricCone.instMeasurableSpace
    have : BorelSpace (MetricCone N) := ⟨rfl⟩
    exact Metric.MetricCone.continuous_coneScale_prod.measurable2
      (Real.continuous_sqrt.measurable.comp γ.measurable_jacobian)
      (q.measurable_toFun.comp γ.measurable)
  integrable_rad_sq := by
    have heq : (fun x ↦ (Metric.coneScale (Real.sqrt (γ.jacobian x)) (q (γ x))).rad ^ 2) =
        fun x ↦ γ.jacobian x • (q (γ x)).rad ^ 2 := funext fun x ↦ by
      rw [Metric.rad_coneScale (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (γ.jacobian_nonneg x), smul_eq_mul]
    rw [heq, γ.integrable_jacobian_smul_comp_iff (fun y ↦ (q y).rad ^ 2)]
    exact q.integrable_rad_sq

@[simp, grind =]
lemma coneAct_apply (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) (x : M) :
    coneAct q γ x = Metric.coneScale (Real.sqrt (γ.jacobian x)) (q (γ x)) := rfl

@[simp, grind =]
lemma coneAct_constVertex (γ : OrientedBiLipDiffeo o) :
    coneAct (ConeL2.constVertex (N := N) (TauCeti.riemannianVolume I M)) γ =
      ConeL2.constVertex (TauCeti.riemannianVolume I M) := by ext x; simp

lemma coneAct_rad_sq (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) (x : M) :
    (coneAct q γ x).rad ^ 2 = γ.jacobian x * (q (γ x)).rad ^ 2 := by
  rw [coneAct_apply, Metric.rad_coneScale (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (γ.jacobian_nonneg x)]

/-- **Isometry of the half-density action**: acting on the right by any
$\gamma \in \Gamma(M)$ preserves `MeasureTheory.coneL2Dist`. -/
theorem coneL2Dist_coneAct_right (δ : ℝ)
    (q₁ q₂ : ConeL2 (N := N) (TauCeti.riemannianVolume I M)) (γ : OrientedBiLipDiffeo o) :
    coneL2Dist δ (coneAct q₁ γ) (coneAct q₂ γ) = coneL2Dist δ q₁ q₂ := by
  rw [coneL2Dist_def, coneL2Dist_def]; congr 1
  have heq : (fun x ↦ Metric.coneScaledDist δ (coneAct q₁ γ x) (coneAct q₂ γ x) ^ 2) =
      fun x ↦ γ.jacobian x * Metric.coneScaledDist δ (q₁ (γ x)) (q₂ (γ x)) ^ 2 :=
    funext fun x ↦ by
      rw [coneAct_apply, coneAct_apply, Metric.coneScaledDist_coneScale (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (γ.jacobian_nonneg x)]
  rw [heq, γ.integral_jacobian_mul_comp (fun y ↦ Metric.coneScaledDist δ (q₁ y) (q₂ y) ^ 2)]

/-- Pushing forward `coneSourceMeasure (coneAct q γ)` along `γ` recovers `coneSourceMeasure q`. -/
theorem coneSourceMeasure_coneAct (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) :
    (coneSourceMeasure (coneAct q γ)).map γ = coneSourceMeasure q := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply γ.measurable hs,
    coneSourceMeasure_apply _ (hs.preimage γ.measurable), coneSourceMeasure_apply _ hs,
    ← lintegral_indicator (hs.preimage γ.measurable), ← lintegral_indicator hs]
  have heq : (fun x ↦ (γ ⁻¹' s).indicator
      (fun x ↦ ENNReal.ofReal ((coneAct q γ x).rad ^ 2)) x) =
      fun x ↦ ENNReal.ofReal (γ.jacobian x) *
        s.indicator (fun y ↦ ENNReal.ofReal ((q y).rad ^ 2)) (γ x) := funext fun x ↦ by
    by_cases hxs : γ x ∈ s
    · rw [indicator_of_mem (show x ∈ γ ⁻¹' s from hxs), indicator_of_mem hxs, coneAct_rad_sq,
        ENNReal.ofReal_mul (γ.jacobian_nonneg x)]
    · simp [hxs]
  simp_rw [heq]; exact γ.lintegral_jacobian_mul_comp _

/-- **Gauge invariance of the pushforward measure**: the directional pushforward measure on $N$ is
invariant under the half-density action of $\Gamma(M)$. -/
theorem conePushforwardMeasure_coneAct [MeasurableSpace N] [BorelSpace N]
    (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) (u₀ : N) :
    conePushforwardMeasure (coneAct q γ) u₀ = conePushforwardMeasure q u₀ := by
  have hae :
      dirPart (coneAct q γ) u₀ =ᵐ[coneSourceMeasure (coneAct q γ)] dirPart q u₀ ∘ γ := by
    rw [coneSourceMeasure_def]
    filter_upwards [(withDensity_absolutelyContinuous _ _) γ.ae_jacobian_pos] with x hx
    simp only [dirPart_def, Function.comp_apply, coneAct_apply]
    cases q (γ x) with
    | vertex => simp
    | ray u r hr => simp [Metric.coneScale_ray (Real.sqrt_pos.2 hx)]
  rw [conePushforwardMeasure_def, Measure.map_congr hae,
    ← Measure.map_map (measurable_dirPart q u₀) γ.measurable,
    coneSourceMeasure_coneAct, ← conePushforwardMeasure_def]

end ConeAct

end Manifold

end
