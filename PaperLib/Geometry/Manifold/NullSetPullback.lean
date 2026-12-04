module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import TauCeti.Geometry.Manifold.Submersion.Split

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Chartwise Null-Set Pullbacks, Submanifold Nullity, and Quotient Descent

This module develops chartwise Haar-null set theory (`TauCeti.IsNullSet`) and smooth
quotient/lift principles on finite-dimensional real manifolds (`namespace Manifold`):

1. **Strict-codimension embedded submanifolds are null**: every `d`-dimensional `C^r` embedded
   submanifold (`1 ≤ r`) with `d < finrank ℝ E` in a finite-dimensional boundaryless `C^r` real
   manifold is chartwise Haar-null (`Manifold.isNullSet_of_isEmbeddedSubmanifold_lt`,
   `Manifold.IsEmbeddedSubmanifold.isNullSet_of_lt`).
2. **Pullback of null sets along submersions and local diffeomorphisms**: preimages of chartwise
   Haar-null sets under `C¹` submersions, maps with everywhere surjective differential, and
   iterates of maps with everywhere bijective differential remain chartwise Haar-null
   (`Manifold.isNullSet_preimage_of_isDiffSubmersionAt`,
   `Manifold.isNullSet_preimage_of_surjective_mfderiv`,
   `Manifold.isNullSet_preimage_of_isSubmersion`,
   `Manifold.isNullSet_preimage_of_bijective_mfderiv`,
   `Manifold.isNullSet_preimage_iterate_of_bijective_mfderiv`).
3. **Quotient descent and ambient submanifold lifting**: descent of `C^m` smoothness and
   differential bijectivity across a surjective `C^r` submersion (`1 ≤ r`), together with
   smoothness and differential intertwining for lifts of `C^r` ambient maps across smooth
   embeddings (`Manifold.contMDiff_of_submersion_descend`,
   `Manifold.bijective_mfderiv_of_submersion_descend`,
   `Manifold.contMDiff_lift_of_isSmoothEmbedding`,
   `Manifold.mfderiv_lift_of_isSmoothEmbedding`).
4. **Nontrivial witnesses on `ℝ` and `ℝ × ℝ`**: nullity of `{0} ⊆ ℝ` and
   `{0} ×ˢ Set.univ ⊆ ℝ × ℝ`, and failure of nullity on `[0, 1] ⊆ ℝ` and on preimages of
   constant maps.

## Main declarations

- `Manifold.isNullSet_of_isEmbeddedSubmanifold_lt`,
  `Manifold.IsEmbeddedSubmanifold.isNullSet_of_lt`.
- `Manifold.isNullSet_preimage_of_isDiffSubmersionAt`,
  `Manifold.isNullSet_preimage_of_surjective_mfderiv`,
  `Manifold.isNullSet_preimage_of_isSubmersion`,
  `Manifold.isNullSet_preimage_of_bijective_mfderiv`,
  `Manifold.isNullSet_preimage_iterate_of_bijective_mfderiv`.
- `Manifold.contMDiff_of_submersion_descend`,
  `Manifold.bijective_mfderiv_of_submersion_descend`,
  `Manifold.contMDiff_lift_of_isSmoothEmbedding`,
  `Manifold.mfderiv_lift_of_isSmoothEmbedding`.
- `Manifold.isNullSet_singleton_zero_real`,
  `Manifold.isNullSet_singleton_zero_prod_univ_real`,
  `Manifold.not_isNullSet_Icc_real`,
  `Manifold.not_isNullSet_preimage_const_zero_real`.
-/

@[expose] public section

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Manifold

section NullSetSubmanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every `d`-dimensional `C¹` embedded submanifold of strict codimension (`d < finrank ℝ E`)
in a finite-dimensional boundaryless `C¹` real manifold is chartwise Haar-null
(`TauCeti.IsNullSet`). -/
theorem isNullSet_of_isEmbeddedSubmanifold_lt [IsManifold I 1 M] {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I 1 d Z) (hd : d < Module.finrank ℝ E) :
    TauCeti.IsNullSet I Z := by
  rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet]
  let m := Module.finrank ℝ E
  let F := Fin d → ℝ
  let G := Fin (m - d) → ℝ
  let S_slice : Set (F × G) := Set.univ ×ˢ ({0} : Set G)
  have hm_eq : Module.finrank ℝ (F × G) = m := by
    simp only [F, G, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  have hS_null : μH[(m : ℝ)] S_slice = 0 := by
    let L : Submodule ℝ (F × G) := LinearMap.ker (ContinuousLinearMap.snd ℝ F G).toLinearMap
    have hL_coe : (L : Set (F × G)) = S_slice := by
      ext ⟨u, v⟩
      simp [L, S_slice]
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have hpos : 0 < m - d := Nat.sub_pos_of_lt hd
      have hmem : ((0 : F), fun _ : Fin (m - d) ↦ (1 : ℝ)) ∈ L := htop ▸ Submodule.mem_top
      have h0 : (1 : ℝ) = 0 := congrFun (LinearMap.mem_ker.1 hmem) ⟨0, hpos⟩
      exact one_ne_zero h0
    have hHaar : ∀ μ : Measure (F × G), μ.IsAddHaarMeasure → μ S_slice = 0 := fun μ _ ↦ by
      rw [← hL_coe]
      exact Measure.addHaar_submodule μ L hL_ne_top
    have hNull : TauCeti.IsNullSet 𝓘(ℝ, F × G) S_slice := by
      rw [TauCeti.isNullSet_iff]
      intro x μ _
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
        PartialEquiv.refl_coe, image_id] using hHaar μ inferInstance
    rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet,
      isChartHausdorffMeasureZero_modelSpace_iff, hm_eq] at hNull
    exact hNull
  rw [isChartHausdorffMeasureZero_iff]
  intro x₀
  choose e he_src he_slice _ he_symm using
    fun y : Z ↦ ((isEmbeddedSubmanifold_def I 1 d Z).1 hZ).2 y y.2
  let V : Z → Set E := fun y ↦
    (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (e y).source
  have hV_open : ∀ y : Z, IsOpen (V y) := fun y ↦
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (e y).open_source
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hZ_sub : extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source) ⊆
      ⋃ y ∈ c, (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) ∩ V y := by
    rintro w ⟨z, ⟨hzZ, hzsrc⟩, rfl⟩
    have hw_mem : extChartAt I x₀ z ∈ V ⟨z, hzZ⟩ :=
      ⟨(extChartAt I x₀).map_source hzsrc, by
        simpa only [mem_preimage, (extChartAt I x₀).left_inv hzsrc] using he_src ⟨z, hzZ⟩⟩
    have hw_cov : extChartAt I x₀ z ∈ ⋃ y ∈ c, V y := by
      rw [hcov]
      exact mem_iUnion.2 ⟨⟨z, hzZ⟩, hw_mem⟩
    obtain ⟨y, hyc, hyV⟩ := mem_iUnion₂.1 hw_cov
    exact mem_biUnion hyc ⟨mem_image_of_mem _ ⟨hzZ, hzsrc⟩, hyV⟩
  refine measure_mono_null hZ_sub ?_
  have := hcc.to_subtype
  rw [biUnion_eq_iUnion]
  refine measure_iUnion_null fun y ↦ ?_
  let U : Set (F × G) := (e y.1).target ∩ (e y.1).symm ⁻¹' (extChartAt I x₀).source
  have hU_open : IsOpen U :=
    (e y.1).continuousOn_invFun.isOpen_inter_preimage (e y.1).open_target
      (isOpen_extChartAt_source x₀)
  have hcd : ContDiffOn ℝ 1 (extChartAt I x₀ ∘ (e y.1).symm) U := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I x₀) (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have h2 : ContMDiffOn 𝓘(ℝ, F × G) I 1 (e y.1).symm U :=
      (he_symm y.1).mono inter_subset_left
    exact (h1.comp h2 fun _ hw ↦ hw.2).contDiffOn
  have himg_sub : (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) ∩ V y.1 ⊆
      (extChartAt I x₀ ∘ (e y.1).symm) '' (U ∩ S_slice) := by
    rintro w ⟨⟨z, ⟨hzZ, hzsrc⟩, rfl⟩, -, hzV⟩
    have hze : z ∈ (e y.1).source := by
      simpa only [mem_preimage, (extChartAt I x₀).left_inv hzsrc] using hzV
    refine ⟨e y.1 z, ⟨⟨(e y.1).map_source hze, ?_⟩, ?_⟩, ?_⟩
    · simpa only [mem_preimage, (e y.1).left_inv hze] using hzsrc
    · exact (he_slice y.1).mem_iff hze |>.1 hzZ
    · simp only [Function.comp_apply, (e y.1).left_inv hze]
  have hUS_null : μH[(m : ℝ)] (U ∩ S_slice) = 0 := measure_mono_null inter_subset_right hS_null
  exact measure_mono_null himg_sub
    (hausdorffMeasure_image_eq_zero_of_contDiffOn hU_open hcd inter_subset_left hUS_null)

/-- Regularity-polymorphic form of `Manifold.isNullSet_of_isEmbeddedSubmanifold_lt`: every
`d`-dimensional `C^r` embedded submanifold (`1 ≤ r`) with `d < finrank ℝ E` is chartwise
Haar-null. -/
theorem IsEmbeddedSubmanifold.isNullSet_of_lt {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) (hd : d < Module.finrank ℝ E) :
    TauCeti.IsNullSet I Z := by
  have : IsManifold I 1 M := .of_le hr
  exact isNullSet_of_isEmbeddedSubmanifold_lt (isEmbeddedSubmanifold_mono_regularity hr hZ) hd

end NullSetSubmanifold

section NullSetPullback

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

private lemma isNullSet_preimage_of_isDiffSubmersionAt_chart
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hsub : ∀ x : M, TauCeti.IsDiffSubmersionAt I J f x)
    {S : Set N} (hS : TauCeti.IsNullSet J S) (x₀ x : M) :
    let hs := (hf.contMDiffOn).isSubmersionAtOfComplement_of_surjective_mfderiv
      isOpen_univ (mem_univ x) le_rfl
      (TauCeti.isRegularPoint_iff.1 (TauCeti.isDiffSubmersionAt_iff_isRegularPoint.1 (hsub x)))
    let W : Set M :=
      (extChartAt I x₀).source ∩ hs.domChart.source ∩ f ⁻¹' (extChartAt J (f x)).source
    μH[(Module.finrank ℝ E : ℝ)] (extChartAt I x₀ '' ((f ⁻¹' S) ∩ W)) = 0 := by
  intro hs W
  let m := Module.finrank ℝ E
  let p := Module.finrank ℝ F
  let K := Fin (m - p) → ℝ
  let L : E ≃L[ℝ] F × K := hs.equiv
  let A₀ : Set F := extChartAt J (f x) '' (S ∩ (extChartAt J (f x)).source)
  have hA₀_null : μH[(p : ℝ)] A₀ = 0 := by
    have hSc := (isChartHausdorffMeasureZero_finrank_iff_isNullSet J S).2 hS
    exact hSc.chartwise (f x)
  let U_N : Set F :=
    (extChartAt J (f x)).target ∩ (extChartAt J (f x)).symm ⁻¹' hs.codChart.source
  have hU_N_open : IsOpen U_N :=
    (continuousOn_extChartAt_symm (f x)).isOpen_inter_preimage
      (isOpen_extChartAt_target (f x)) hs.codChart.open_source
  let τ_N : F → F := hs.codChart.extend J ∘ (extChartAt J (f x)).symm
  have hτ_N_cd : ContDiffOn ℝ 1 τ_N U_N := by
    have h1 : ContMDiffOn J 𝓘(ℝ, F) 1 (hs.codChart.extend J) hs.codChart.source :=
      hs.codChart.contMDiffOn_extend hs.codChart_mem_maximalAtlas
    have h2 : ContMDiffOn 𝓘(ℝ, F) J 1 (extChartAt J (f x)).symm U_N :=
      (contMDiffOn_extChartAt_symm (I := J) (x := f x)).mono inter_subset_left
    exact (h1.comp h2 fun _ hw ↦ hw.2).contDiffOn
  let B₀ : Set F := τ_N '' (A₀ ∩ U_N)
  have hB₀_null : μH[(p : ℝ)] B₀ = 0 :=
    hausdorffMeasure_image_eq_zero_of_contDiffOn hU_N_open hτ_N_cd inter_subset_right
      (measure_mono_null inter_subset_left hA₀_null)
  have hB₀_haar : (Measure.addHaar : Measure F) B₀ = 0 := by
    have hB₀_cs : TauCeti.IsNullSet 𝓘(ℝ, F) B₀ := by
      rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet,
        isChartHausdorffMeasureZero_modelSpace_iff]
      exact hB₀_null
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
      PartialEquiv.refl_coe, image_id] using hB₀_cs.chartwise 0 Measure.addHaar
  let μ_F : Measure F := Measure.addHaar
  let μ_K : Measure K := Measure.addHaar
  have hprod_haar : (μ_F.prod μ_K).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ_F μ_K
  have hfst_null : (μ_F.prod μ_K) (Prod.fst ⁻¹' B₀) = 0 :=
    Measure.quasiMeasurePreserving_fst.preimage_null hB₀_haar
  have hE_haar : ∀ μ : Measure E, μ.IsAddHaarMeasure → μ (L ⁻¹' (Prod.fst ⁻¹' B₀)) = 0 :=
    fun μ _ ↦
      (L.toContinuousAddEquiv.quasiMeasurePreserving_addHaar μ (μ_F.prod μ_K)).preimage_null
        hfst_null
  have hE_null : μH[(m : ℝ)] (L ⁻¹' (Prod.fst ⁻¹' B₀)) = 0 := by
    have hNull : TauCeti.IsNullSet 𝓘(ℝ, E) (L ⁻¹' (Prod.fst ⁻¹' B₀)) := by
      rw [TauCeti.isNullSet_iff]
      intro z μ _
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
        PartialEquiv.refl_coe, image_id] using hE_haar μ inferInstance
    rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet,
      isChartHausdorffMeasureZero_modelSpace_iff] at hNull
    exact hNull
  let C₀ : Set E := hs.domChart.extend I '' ((f ⁻¹' S) ∩ W)
  have hC₀_sub : C₀ ⊆ L ⁻¹' (Prod.fst ⁻¹' B₀) := by
    rintro u ⟨z, ⟨hzS, hzW⟩, rfl⟩
    have hz_dom : z ∈ (hs.domChart.extend I).source := by
      rw [OpenPartialHomeomorph.extend_source]
      exact hzW.1.2
    have hz_tgt : hs.domChart.extend I z ∈ (hs.domChart.extend I).target :=
      (hs.domChart.extend I).map_source hz_dom
    have hwin : hs.codChart.extend J (f z) = (L (hs.domChart.extend I z)).1 := by
      simpa only [Function.comp_apply, (hs.domChart.extend I).left_inv hz_dom] using
        hs.writtenInCharts hz_tgt
    have hfz_src : f z ∈ (extChartAt J (f x)).source := hzW.2
    have hfz_cod : f z ∈ hs.codChart.source := hs.source_subset_preimage_source hzW.1.2
    refine mem_preimage.2 (mem_preimage.2 ⟨extChartAt J (f x) (f z), ⟨?_, ?_⟩, ?_⟩)
    · exact mem_image_of_mem _ ⟨hzS, hfz_src⟩
    · exact ⟨(extChartAt J (f x)).map_source hfz_src, by
        simpa only [mem_preimage, (extChartAt J (f x)).left_inv hfz_src] using hfz_cod⟩
    · simp only [τ_N, Function.comp_apply, (extChartAt J (f x)).left_inv hfz_src, hwin]
  have hC₀_null : μH[(m : ℝ)] C₀ = 0 := measure_mono_null hC₀_sub hE_null
  let U_M : Set E :=
    (hs.domChart.extend I).target ∩ (hs.domChart.extend I).symm ⁻¹' (extChartAt I x₀).source
  have hU_M_open : IsOpen U_M := by
    have hcont : ContinuousOn (hs.domChart.extend I).symm (hs.domChart.extend I).target :=
      (contMDiffOn_extend_symm hs.domChart_mem_maximalAtlas).continuousOn.mono
        (by rw [OpenPartialHomeomorph.extend_target'])
    exact hcont.isOpen_inter_preimage hs.domChart.isOpen_extend_target
      (isOpen_extChartAt_source x₀)
  let τ_M : E → E := extChartAt I x₀ ∘ (hs.domChart.extend I).symm
  have hτ_M_cd : ContDiffOn ℝ 1 τ_M U_M := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I x₀) (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have h2 : ContMDiffOn 𝓘(ℝ, E) I 1 (hs.domChart.extend I).symm U_M :=
      (contMDiffOn_extend_symm hs.domChart_mem_maximalAtlas).mono
        (inter_subset_left.trans (by rw [OpenPartialHomeomorph.extend_target']))
    exact (h1.comp h2 fun _ hw ↦ hw.2).contDiffOn
  have himg_sub : extChartAt I x₀ '' ((f ⁻¹' S) ∩ W) ⊆ τ_M '' (C₀ ∩ U_M) := by
    rintro w ⟨z, ⟨hzS, hzW⟩, rfl⟩
    have hz_dom : z ∈ (hs.domChart.extend I).source := by
      rw [OpenPartialHomeomorph.extend_source]
      exact hzW.1.2
    refine ⟨hs.domChart.extend I z, ⟨mem_image_of_mem _ ⟨hzS, hzW⟩,
      (hs.domChart.extend I).map_source hz_dom, ?_⟩, ?_⟩
    · simpa only [mem_preimage, (hs.domChart.extend I).left_inv hz_dom] using hzW.1.1
    · simp only [τ_M, Function.comp_apply, (hs.domChart.extend I).left_inv hz_dom]
  exact measure_mono_null himg_sub
    (hausdorffMeasure_image_eq_zero_of_contDiffOn hU_M_open hτ_M_cd inter_subset_right
      (measure_mono_null inter_subset_left hC₀_null))

/-- **Null-set pullback under a `C¹` submersion**: if `f : M → N` is `C¹` between
finite-dimensional boundaryless `C¹` manifolds and `TauCeti.IsDiffSubmersionAt I J f x` holds at
every `x : M`, then the preimage `f ⁻¹' S` of any chartwise Haar-null set `S ⊆ N` is chartwise
Haar-null in `M`. -/
theorem isNullSet_preimage_of_isDiffSubmersionAt {f : M → N} (hf : ContMDiff I J 1 f)
    (hsub : ∀ x : M, TauCeti.IsDiffSubmersionAt I J f x)
    {S : Set N} (hS : TauCeti.IsNullSet J S) :
    TauCeti.IsNullSet I (f ⁻¹' S) := by
  rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet, isChartHausdorffMeasureZero_iff]
  intro x₀
  let hs (x : M) := (hf.contMDiffOn).isSubmersionAtOfComplement_of_surjective_mfderiv
    isOpen_univ (mem_univ x) le_rfl
    (TauCeti.isRegularPoint_iff.1 (TauCeti.isDiffSubmersionAt_iff_isRegularPoint.1 (hsub x)))
  let W (x : (extChartAt I x₀).source) : Set M :=
    (extChartAt I x₀).source ∩ (hs x.1).domChart.source ∩ f ⁻¹' (extChartAt J (f x.1)).source
  let V (x : (extChartAt I x₀).source) : Set E :=
    (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      ((hs x.1).domChart.source ∩ f ⁻¹' (extChartAt J (f x.1)).source)
  have hV_open : ∀ x : (extChartAt I x₀).source, IsOpen (V x) := fun x ↦
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((hs x.1).domChart.open_source.inter
        ((isOpen_extChartAt_source (f x.1)).preimage hf.continuous))
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hsub_cov : extChartAt I x₀ '' ((f ⁻¹' S) ∩ (extChartAt I x₀).source) ⊆
      ⋃ x ∈ c, extChartAt I x₀ '' ((f ⁻¹' S) ∩ W x) := by
    rintro w ⟨z, ⟨hzS, hzsrc⟩, rfl⟩
    have hw_mem : extChartAt I x₀ z ∈ V ⟨z, hzsrc⟩ :=
      ⟨(extChartAt I x₀).map_source hzsrc, by
        simpa only [mem_preimage, (extChartAt I x₀).left_inv hzsrc] using
          ⟨(hs z).mem_domChart_source, mem_extChartAt_source (f z)⟩⟩
    have hw_cov : extChartAt I x₀ z ∈ ⋃ x ∈ c, V x := by
      rw [hcov]
      exact mem_iUnion.2 ⟨⟨z, hzsrc⟩, hw_mem⟩
    obtain ⟨x, hxc, hxV⟩ := mem_iUnion₂.1 hw_cov
    have hz_in : z ∈ (hs x.1).domChart.source ∩ f ⁻¹' (extChartAt J (f x.1)).source := by
      simpa only [mem_preimage, (extChartAt I x₀).left_inv hzsrc] using hxV.2
    exact mem_biUnion hxc (mem_image_of_mem _ ⟨hzS, ⟨hzsrc, hz_in.1⟩, hz_in.2⟩)
  refine measure_mono_null hsub_cov ?_
  have := hcc.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun x ↦
    isNullSet_preimage_of_isDiffSubmersionAt_chart hf hsub hS x₀ x.1.1

/-- **Null-set pullback under a `C¹` map with everywhere surjective differential**. -/
theorem isNullSet_preimage_of_surjective_mfderiv {f : M → N} (hf : ContMDiff I J 1 f)
    (hsurj : ∀ x : M, Function.Surjective (mfderiv I J f x))
    {S : Set N} (hS : TauCeti.IsNullSet J S) :
    TauCeti.IsNullSet I (f ⁻¹' S) :=
  isNullSet_preimage_of_isDiffSubmersionAt hf
    (fun x ↦ TauCeti.isDiffSubmersionAt_iff_isRegularPoint.2
      (TauCeti.isRegularPoint_iff.2 (hsurj x)))
    hS

/-- **Null-set pullback under a `C¹` submersion** (`Manifold.IsSubmersion`). -/
theorem isNullSet_preimage_of_isSubmersion {f : M → N} (hsub : IsSubmersion I J 1 f)
    {S : Set N} (hS : TauCeti.IsNullSet J S) :
    TauCeti.IsNullSet I (f ⁻¹' S) :=
  isNullSet_preimage_of_isDiffSubmersionAt hsub.contMDiff
    (fun x ↦ TauCeti.isDiffSubmersionAt_iff.2
      ((hsub.isSubmersionAt x).hasRightInverse_mfderiv one_ne_zero)) hS

/-- **Null-set pullback under a `C¹` local diffeomorphism**: if `φ : M → M` is `C¹` with
bijective differential everywhere on a finite-dimensional boundaryless `C¹` manifold, then
`φ ⁻¹' S` is chartwise Haar-null whenever `S` is. -/
theorem isNullSet_preimage_of_bijective_mfderiv {φ : M → M} (hφ : ContMDiff I I 1 φ)
    (hbij : ∀ x : M, Function.Bijective (mfderiv I I φ x))
    {S : Set M} (hS : TauCeti.IsNullSet I S) :
    TauCeti.IsNullSet I (φ ⁻¹' S) :=
  isNullSet_preimage_of_surjective_mfderiv hφ (fun x ↦ (hbij x).surjective) hS

/-- **Iterated null-set pullback under a `C¹` local diffeomorphism**: for every `t : ℕ`,
`(φ^[t]) ⁻¹' S` is chartwise Haar-null whenever `S` is. -/
theorem isNullSet_preimage_iterate_of_bijective_mfderiv {φ : M → M} (hφ : ContMDiff I I 1 φ)
    (hbij : ∀ x : M, Function.Bijective (mfderiv I I φ x))
    {S : Set M} (hS : TauCeti.IsNullSet I S) (t : ℕ) :
    TauCeti.IsNullSet I ((φ^[t]) ⁻¹' S) := by
  induction t generalizing S with
  | zero => simpa using hS
  | succ k ih =>
    rw [Function.iterate_succ', Set.preimage_comp]
    exact ih (isNullSet_preimage_of_bijective_mfderiv hφ hbij hS)

end NullSetPullback

section QuotientAndLift

/-- **Quotient Smoothness Lemma**: if `π : M → N` is a surjective `C^r` submersion (`1 ≤ r`)
from a boundaryless finite-dimensional manifold to a finite-dimensional manifold, `Φ : M → M` is
`C^m` (`m ≤ r`), and `φ : N → N` satisfies `π ∘ Φ = φ ∘ π`, then `φ` is `C^m`. -/
theorem contMDiff_of_submersion_descend
    {E H M F G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {r m : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) (hm : m ≤ r)
    {π : M → N} (hπ : ContMDiff I J r π) (hsurj : Function.Surjective π)
    (hsub : ∀ x : M, TauCeti.IsDiffSubmersionAt I J π x)
    {Φ : M → M} {φ : N → N} (hΦ : ContMDiff I I m Φ) (hcomm : π ∘ Φ = φ ∘ π) :
    ContMDiff J J m φ := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have hsubx := (hπ.contMDiffOn).isSubmersionAtOfComplement_of_surjective_mfderiv
    isOpen_univ (mem_univ x) hr
    (TauCeti.isRegularPoint_iff.1 (TauCeti.isDiffSubmersionAt_iff_isRegularPoint.1 (hsub x)))
  obtain ⟨U, hU_open, hπxU, s, -, hs_cd, hs_sec⟩ := hsubx.exists_contMDiffOn_section
  have hcomp_cd : ContMDiffOn J J m (π ∘ Φ ∘ s) U :=
    ((hπ.of_le hm).comp hΦ).comp_contMDiffOn (hs_cd.of_le hm)
  refine (hcomp_cd.contMDiffAt (hU_open.mem_nhds hπxU)).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hπxU] with z hz
  have h1 : φ z = φ (π (s z)) := by rw [hs_sec z hz]
  have h2 : φ (π (s z)) = π (Φ (s z)) := congrFun hcomm.symm (s z)
  exact h1.trans h2

/-- **Quotient Local-Diffeomorphism Lemma**: under the hypotheses of
`Manifold.contMDiff_of_submersion_descend` with `1 ≤ m`, if `mfderiv I I Φ x` is surjective for
every `x : M`, then `mfderiv J J φ (π x)` is bijective for every `x : M`. -/
theorem bijective_mfderiv_of_submersion_descend
    {E H M F G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {r m : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmr : m ≤ r)
    {π : M → N} (hπ : ContMDiff I J r π) (hsurj : Function.Surjective π)
    (hsub : ∀ x : M, TauCeti.IsDiffSubmersionAt I J π x)
    {Φ : M → M} {φ : N → N} (hΦ : ContMDiff I I m Φ) (hcomm : π ∘ Φ = φ ∘ π)
    (hΦ_surj : ∀ x : M, Function.Surjective (mfderiv I I Φ x)) (x : M) :
    Function.Bijective (mfderiv J J φ (π x)) := by
  have hm0 : m ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hm1
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hφ := contMDiff_of_submersion_descend hr hmr hπ hsurj hsub hΦ hcomm
  have hπ_md : ∀ z : M, MDifferentiableAt I J π z := fun z ↦ (hπ z).mdifferentiableAt hr0
  have hΦ_md : MDifferentiableAt I I Φ x := (hΦ x).mdifferentiableAt hm0
  have hφ_md : MDifferentiableAt J J φ (π x) := (hφ (π x)).mdifferentiableAt hm0
  have hfun : (π ∘ Φ) =ᶠ[𝓝 x] (φ ∘ π) := Filter.Eventually.of_forall (congrFun hcomm)
  have hdiff_eq : mfderiv I J (π ∘ Φ) x =
      (tangentSpaceCast J (φ (π x)) (π (Φ x))).toContinuousLinearMap.comp
        (mfderiv I J (φ ∘ π) x) :=
    hfun.mfderiv_eq
  rw [mfderiv_comp x (hπ_md (Φ x)) hΦ_md, mfderiv_comp x hφ_md (hπ_md x)] at hdiff_eq
  have hlhs_surj : Function.Surjective
      ((mfderiv I J π (Φ x)).comp (mfderiv I I Φ x)) :=
    (TauCeti.isRegularPoint_iff.1 (TauCeti.isDiffSubmersionAt_iff_isRegularPoint.1
      (hsub (Φ x)))).comp (hΦ_surj x)
  rw [hdiff_eq] at hlhs_surj
  have hφ_surj : Function.Surjective (mfderiv J J φ (π x)) := by
    intro w
    obtain ⟨u, hu⟩ := hlhs_surj (tangentSpaceCast J (φ (π x)) (π (Φ x)) w)
    exact ⟨mfderiv I J π x u, (tangentSpaceCast J (φ (π x)) (π (Φ x))).injective hu⟩
  have hφ_inj : Function.Injective (mfderiv J J φ (π x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv J J φ (π x)).toLinearMap) rfl).2 hφ_surj
  exact ⟨hφ_inj, hφ_surj⟩

/-- **Ambient-to-submanifold smooth lift**: if `F : E₁ → E₂` is `C^r` on an open set `U`
containing `Z₁` and maps `Z₁` into `Z₂`, and both `Z₁` and `Z₂` carry `C^r` smooth-embedding
manifold structures, then the induced map `Z₁ → Z₂` is `C^r`. -/
theorem contMDiff_lift_of_isSmoothEmbedding
    {E₁ E₂ F₁ F₂ H₁ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ F₂ H₂}
    {r : ℕ∞ω} {Z₁ : Set E₁} {Z₂ : Set E₂}
    [ChartedSpace H₁ Z₁] [ChartedSpace H₂ Z₂]
    (hEmb₁ : IsSmoothEmbedding I₁ 𝓘(ℝ, E₁) r (Subtype.val : Z₁ → E₁))
    (hEmb₂ : IsSmoothEmbedding I₂ 𝓘(ℝ, E₂) r (Subtype.val : Z₂ → E₂))
    {U : Set E₁} (hZU : Z₁ ⊆ U) {F : E₁ → E₂} (hF : ContDiffOn ℝ r F U)
    (hmap : ∀ x ∈ Z₁, F x ∈ Z₂) :
    ContMDiff I₁ I₂ r (fun x : Z₁ ↦ (⟨F x.1, hmap x.1 x.2⟩ : Z₂)) := by
  rw [hEmb₂.contMDiff_iff_comp]
  have hF_md : ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) r F U := hF.contMDiffOn
  exact hF_md.comp_contMDiff hEmb₁.contMDiff fun x ↦ hZU x.2

/-- **Ambient-to-submanifold differential intertwining**: for a `C^r` ambient map (`1 ≤ r`)
preserving embedded submanifolds `Z₁ ⊆ E₁` and `Z₂ ⊆ E₂`, the differential of the induced map
`φ : Z₁ → Z₂` corresponds under the embedding differentials `d(Subtype.val)` to `fderiv ℝ F x`. -/
theorem mfderiv_lift_of_isSmoothEmbedding
    {E₁ E₂ F₁ F₂ H₁ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ F₂ H₂}
    {r : ℕ∞ω} (hr : 1 ≤ r) {Z₁ : Set E₁} {Z₂ : Set E₂}
    [ChartedSpace H₁ Z₁] [ChartedSpace H₂ Z₂]
    (hEmb₁ : IsSmoothEmbedding I₁ 𝓘(ℝ, E₁) r (Subtype.val : Z₁ → E₁))
    (hEmb₂ : IsSmoothEmbedding I₂ 𝓘(ℝ, E₂) r (Subtype.val : Z₂ → E₂))
    {U : Set E₁} (hU : IsOpen U) (hZU : Z₁ ⊆ U) {F : E₁ → E₂} (hF : ContDiffOn ℝ r F U)
    (hmap : ∀ x ∈ Z₁, F x ∈ Z₂) (x : Z₁) (v : TangentSpace I₁ x) :
    NormedSpace.fromTangentSpace (F x.1)
        (mfderiv I₂ 𝓘(ℝ, E₂) (Subtype.val : Z₂ → E₂) ⟨F x.1, hmap x.1 x.2⟩
          (mfderiv I₁ I₂ (fun y : Z₁ ↦ (⟨F y.1, hmap y.1 y.2⟩ : Z₂)) x v)) =
      fderiv ℝ F x.1 (NormedSpace.fromTangentSpace x.1
        (mfderiv I₁ 𝓘(ℝ, E₁) (Subtype.val : Z₁ → E₁) x v)) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let φ : Z₁ → Z₂ := fun y ↦ ⟨F y.1, hmap y.1 y.2⟩
  have hφ_md : MDifferentiableAt I₁ I₂ φ x :=
    ((contMDiff_lift_of_isSmoothEmbedding hEmb₁ hEmb₂ hZU hF hmap) x).mdifferentiableAt hr0
  have hι₂_md : MDifferentiableAt I₂ 𝓘(ℝ, E₂) (Subtype.val : Z₂ → E₂) (φ x) :=
    (hEmb₂.contMDiff (φ x)).mdifferentiableAt hr0
  have hι₁_md : MDifferentiableAt I₁ 𝓘(ℝ, E₁) (Subtype.val : Z₁ → E₁) x :=
    (hEmb₁.contMDiff x).mdifferentiableAt hr0
  have hF_diff : DifferentiableAt ℝ F x.1 :=
    (hF.contDiffAt (hU.mem_nhds (hZU x.2))).differentiableAt hr0
  have hF_md : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) F x.1 := hF_diff.mdifferentiableAt
  have hcomp : (Subtype.val : Z₂ → E₂) ∘ φ = F ∘ (Subtype.val : Z₁ → E₁) := rfl
  have hlhs := mfderiv_comp_apply x hι₂_md hφ_md v
  have hrhs := mfderiv_comp_apply x hF_md hι₁_md v
  have heq : mfderiv I₁ 𝓘(ℝ, E₂) ((Subtype.val : Z₂ → E₂) ∘ φ) x v =
      mfderiv I₁ 𝓘(ℝ, E₂) (F ∘ (Subtype.val : Z₁ → E₁)) x v := by rw [hcomp]
  rw [hlhs, hrhs] at heq
  have heq' := congrArg (NormedSpace.fromTangentSpace (F x.1)) heq
  simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using heq'

end QuotientAndLift

/-! ### Nontrivial witnesses on `ℝ` and `ℝ × ℝ` -/

section Witnesses

/-- Positive witness: `{0} ⊆ ℝ` is chartwise Haar-null. -/
theorem isNullSet_singleton_zero_real :
    TauCeti.IsNullSet 𝓘(ℝ) ({0} : Set ℝ) :=
  isNullSet_of_isEmbeddedSubmanifold_lt
    (isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ)) (r := 1) (0 : ℝ)) (by simp)

/-- Positive witness: `{0} × ℝ ⊆ ℝ²` is chartwise Haar-null. -/
theorem isNullSet_singleton_zero_prod_univ_real :
    TauCeti.IsNullSet 𝓘(ℝ, ℝ × ℝ) (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hpre : (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = Prod.fst ⁻¹' ({0} : Set ℝ) := by
    ext ⟨x, y⟩
    simp
  rw [hpre]
  refine isNullSet_preimage_of_surjective_mfderiv (f := (Prod.fst : ℝ × ℝ → ℝ))
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff (fun p y ↦ ?_)
    isNullSet_singleton_zero_real
  refine ⟨(NormedSpace.fromTangentSpace p).symm (NormedSpace.fromTangentSpace p.1 y, 0), ?_⟩
  have hfd : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) p = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv, hfd]
  simp [ContinuousLinearMap.comp_apply]

/-- Negative witness: `[0, 1] ⊆ ℝ` is not chartwise Haar-null. -/
theorem not_isNullSet_Icc_real :
    ¬ TauCeti.IsNullSet 𝓘(ℝ) (Set.Icc (0 : ℝ) 1) := by
  rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet, Module.finrank_self, Nat.cast_one]
  exact not_isChartHausdorffMeasureZero_Icc_real

/-- Negative witness for non-submersions: the constant map `fun _ : ℝ ↦ (0 : ℝ)` is `C¹` and
`{0} ⊆ ℝ` is chartwise Haar-null, yet its preimage `Set.univ` is not chartwise Haar-null. -/
theorem not_isNullSet_preimage_const_zero_real :
    ¬ TauCeti.IsNullSet 𝓘(ℝ) ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' ({0} : Set ℝ)) := by
  intro hnull
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' ({0} : Set ℝ) := fun _ _ ↦ rfl
  rw [← isChartHausdorffMeasureZero_finrank_iff_isNullSet] at hnull
  have hIcc : IsChartHausdorffMeasureZero 𝓘(ℝ) (Module.finrank ℝ ℝ) (Set.Icc (0 : ℝ) 1) :=
    hnull.mono hsub
  rw [isChartHausdorffMeasureZero_finrank_iff_isNullSet] at hIcc
  exact not_isNullSet_Icc_real hIcc

end Witnesses

end Manifold
