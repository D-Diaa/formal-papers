module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.MixedVolume.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Pyramid Volume Formula for Convex Polytopes

This module establishes the classical pyramid decomposition formula for the volume of a convex
polytope containing an interior point (or relative-interior point) in arbitrary finite-dimensional
real inner product spaces and their linear subspaces, bridging
`PaperLib.Geometry.Convex.MixedVolume.Basic` and
`PaperLib.Geometry.Convex.Polytope.NormalCone`:

- **Submodule facet bridge**: lifting and restricting `IsPolytope`, `IsFace`, and `IsFacet` between
  a finite-dimensional real normed space `E` and any linear subspace `U ≤ E` containing `P`.
- **Supporting hyperplane distance**: for a facet `F` of a full-dimensional polytope `P` containing
  `0` in its interior with outward unit normal `u`, `affineSpan ℝ F = {x | ⟪x, u⟫ = h_P(u)}` and
  `Metric.infDist 0 (affineSpan ℝ F : Set V) = h_P(u)`.
- **Full-dimensional, subspace, and intrinsic-interior pyramid formulas**: expressing
  `(μHE[k] P).toReal` as `(k : ℝ)⁻¹` times the sum over all facets `F` of `P` of
  `Metric.infDist O (affineSpan ℝ F : Set E) * (μHE[k - 1] F).toReal`.
- **Concrete witnesses**: the symmetric square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` and
  embedded into a `2`-dimensional linear subspace of `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Convex.IsPolytope.isPolytope_preimage_submodule`, `Convex.isFace_preimage_submodule_iff`,
  `Convex.isFacet_preimage_submodule_iff`
- `Convex.infDist_zero_affineSpan_eq_inner_of_isFacet`
- `Convex.euclideanHausdorffMeasure_toReal_eq_pyramid_of_interior`,
  `Convex.euclideanHausdorffMeasure_toReal_eq_pyramid_submodule`,
  `Convex.euclideanHausdorffMeasure_toReal_eq_pyramid`
- `Convex.euclideanHausdorffMeasure_toReal_symmSquare_fin3`
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Submodule bridge for polytopes, faces, and facets -/

section SubmoduleBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `P` is a convex polytope contained in a linear subspace `U ≤ E`, then its preimage
`U.subtype ⁻¹' P` in `U` is a convex polytope. -/
theorem IsPolytope.isPolytope_preimage_submodule {U : Submodule ℝ E} {P : Set E}
    (hP : IsPolytope P) (hPU : P ⊆ U) : IsPolytope (U.subtype ⁻¹' P) := by
  classical
  have hV_fin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  let V : Finset E := hV_fin.toFinset
  have hV_sub : (V : Set E) ⊆ U := fun x hx ↦
    hPU (extremePoints_subset (hV_fin.mem_toFinset.mp hx))
  let S : Finset U := V.attach.image fun x ↦ ⟨x.1, hV_sub x.2⟩
  refine ⟨S, ?_⟩
  have himg : U.subtype '' convexHull ℝ (S : Set U) = P := by
    rw [LinearMap.image_convexHull]
    have hS_img : U.subtype '' (S : Set U) = (V : Set E) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨⟨y, hyV⟩, -, hyu⟩ := Finset.mem_image.mp hu
        change y ∈ (V : Set E) at hyV
        change (u : E) ∈ (V : Set E)
        rwa [← congrArg Subtype.val hyu]
      · intro hx
        refine ⟨⟨x, hV_sub hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    rw [hS_img, hV_fin.coe_toFinset]
    exact hP.convexHull_extremePoints.symm
  ext x
  have hx_iff : x ∈ U.subtype ⁻¹' P ↔ (x : E) ∈ U.subtype '' convexHull ℝ (S : Set U) := by
    rw [himg, Set.mem_preimage, Submodule.coe_subtype]
  rw [hx_iff]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

/-- An exposed face `F ⊆ U` of `P ⊆ U` corresponds to an exposed face `U.subtype ⁻¹' F` of
`U.subtype ⁻¹' P` in `U`. -/
theorem isFace_preimage_submodule_iff [FiniteDimensional ℝ E] {U : Submodule ℝ E} {P F : Set E}
    (hPU : P ⊆ U) (hFU : F ⊆ U) :
    IsFace (U.subtype ⁻¹' P) (U.subtype ⁻¹' F) ↔ IsFace P F := by
  rw [isFace_iff, isFace_iff]
  constructor
  · intro hF hFne
    have hFne' : (U.subtype ⁻¹' F).Nonempty := by
      obtain ⟨x, hxF⟩ := hFne
      exact ⟨⟨x, hFU hxF⟩, hxF⟩
    obtain ⟨l, hl⟩ := hF hFne'
    let L : StrongDual ℝ E := l.comp U.orthogonalProjectionOnto
    refine ⟨L, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply, L]
    constructor
    · intro hxF
      have hxU : x ∈ U := hFU hxF
      have hx' : (⟨x, hxU⟩ : U) ∈ U.subtype ⁻¹' F := hxF
      rw [hl] at hx'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Submodule.coe_subtype] at hx'
      refine ⟨hx'.1, fun y hyP ↦ ?_⟩
      have hyU : y ∈ U := hPU hyP
      have hproj_x : U.orthogonalProjectionOnto x = ⟨x, hxU⟩ :=
        U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxU⟩
      have hproj_y : U.orthogonalProjectionOnto y = ⟨y, hyU⟩ :=
        U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyU⟩
      rw [hproj_x, hproj_y]
      exact hx'.2 ⟨y, hyU⟩ hyP
    · rintro ⟨hxP, hmax⟩
      have hxU : x ∈ U := hPU hxP
      have hmem : (⟨x, hxU⟩ : U) ∈
          {u ∈ U.subtype ⁻¹' P | ∀ v ∈ U.subtype ⁻¹' P, l v ≤ l u} := by
        refine ⟨hxP, fun v hv ↦ ?_⟩
        have hproj_v : U.orthogonalProjectionOnto (v : E) = v :=
          U.orthogonalProjectionOnto_mem_subspace_eq_self v
        have hproj_x : U.orthogonalProjectionOnto x = ⟨x, hxU⟩ :=
          U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxU⟩
        rw [← hproj_v, ← hproj_x]
        exact hmax v.1 hv
      rw [← hl] at hmem
      exact hmem
  · intro hF hFne
    have hFne' : F.Nonempty := by
      obtain ⟨u, hu⟩ := hFne
      exact ⟨u.1, hu⟩
    obtain ⟨L, hL⟩ := hF hFne'
    let l : StrongDual ℝ U := L.comp U.subtypeL
    refine ⟨l, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Submodule.coe_subtype,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, l]
    constructor
    · intro huF
      have hu' : (u : E) ∈ F := huF
      rw [hL] at hu'
      exact ⟨hu'.1, fun v hvP ↦ hu'.2 v.1 hvP⟩
    · rintro ⟨huP, hmax⟩
      have hu' : (u : E) ∈ {x ∈ P | ∀ y ∈ P, L y ≤ L x} := by
        refine ⟨huP, fun y hyP ↦ ?_⟩
        exact hmax ⟨y, hPU hyP⟩ hyP
      rw [← hL] at hu'
      exact hu'

private lemma finrank_vectorSpan_preimage_submodule {U : Submodule ℝ E} {S : Set E}
    (hSU : S ⊆ U) :
    Module.finrank ℝ (vectorSpan ℝ (U.subtype ⁻¹' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have himg : U.subtype '' (U.subtype ⁻¹' S) = S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hSU hx⟩, hx, rfl⟩⟩
  have hmap : vectorSpan ℝ S = (vectorSpan ℝ (U.subtype ⁻¹' S)).map U.subtype := by
    calc vectorSpan ℝ S
        = vectorSpan ℝ (U.subtype '' (U.subtype ⁻¹' S)) := by rw [himg]
      _ = (affineSpan ℝ (U.subtype.toAffineMap '' (U.subtype ⁻¹' S))).direction := by
        rw [direction_affineSpan]; rfl
      _ = ((affineSpan ℝ (U.subtype ⁻¹' S)).map U.subtype.toAffineMap).direction := by
        rw [AffineSubspace.map_span]
      _ = (vectorSpan ℝ (U.subtype ⁻¹' S)).map U.subtype := by
        rw [AffineSubspace.map_direction, direction_affineSpan]; rfl
  rw [hmap, Submodule.finrank_map_subtype_eq]

/-- A subset `F ⊆ U` is a facet of `P ⊆ U` in `E` iff `U.subtype ⁻¹' F` is a facet of
`U.subtype ⁻¹' P` in `U`. -/
theorem isFacet_preimage_submodule_iff [FiniteDimensional ℝ E] {U : Submodule ℝ E} {P F : Set E}
    (hPU : P ⊆ U) (hFU : F ⊆ U) :
    IsFacet (U.subtype ⁻¹' P) (U.subtype ⁻¹' F) ↔ IsFacet P F := by
  rw [isFacet_iff_finrank_vectorSpan, isFacet_iff_finrank_vectorSpan,
    isFace_preimage_submodule_iff hPU hFU, finrank_vectorSpan_preimage_submodule hFU,
    finrank_vectorSpan_preimage_submodule hPU]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hFU hx⟩, hx⟩⟩

end SubmoduleBridge

/-! ### 2. Distance from the origin to a facet hyperplane -/

section FacetDistance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma innerSupportFun_pos_of_zero_mem_interior {K : ConvexBody V}
    (h0 : (0 : V) ∈ interior (K : Set V)) {u : V} (hu : u ≠ 0) :
    0 < K.innerSupportFun u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : ((r / 2) / ‖u‖) • u ∈ (K : Set V) := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    linarith
  have hle := K.inner_le_innerSupportFun u hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq, mul_div_assoc,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hu)] at hle
  exact (mul_pos (half_pos hr) (norm_pos_iff.mpr hu)).trans_le hle

private lemma vectorSpan_eq_top_of_interior_nonempty {P : Set V} (hP : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]
  intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ P := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub

private lemma affineSpan_eq_hyperplane_of_isFacet [FiniteDimensional ℝ V] {K : ConvexBody V}
    (h0 : (0 : V) ∈ interior (K : Set V)) {F : Set V} (hF : IsFacet (K : Set V) F)
    {u : V} (hu_norm : ‖u‖ = 1) (hF_supp : F = supportFaceSet (K : Set V) u) :
    (affineSpan ℝ F : Set V) = {x : V | ⟪x, u⟫ = K.innerSupportFun u} := by
  obtain ⟨x₀, hx₀F⟩ := hF.nonempty
  have hx₀_eq : ⟪x₀, u⟫ = K.innerSupportFun u :=
    (mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u x₀).mp (hF_supp ▸ hx₀F) |>.2
  have hle_orth : vectorSpan ℝ F ≤ (ℝ ∙ u)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, haF, b, hbF, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪a -ᵥ b, u⟫ = 0
    rw [vsub_eq_sub, inner_sub_left]
    have ha := (mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u a).mp (hF_supp ▸ haF) |>.2
    have hb := (mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u b).mp (hF_supp ▸ hbF) |>.2
    linarith
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ V := by
    have hdim_K : Module.finrank ℝ (vectorSpan ℝ (K : Set V)) = Module.finrank ℝ V := by
      rw [vectorSpan_eq_top_of_interior_nonempty ⟨0, h0⟩, finrank_top]
    linarith [hF.finrank_vectorSpan]
  have hdim_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ + 1 = Module.finrank ℝ V := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum
    linarith
  have hvec_eq : vectorSpan ℝ F = (ℝ ∙ u)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle_orth (by omega)
  ext x
  rw [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hsub : x -ᵥ x₀ ∈ (ℝ ∙ u)ᗮ := by
      rw [← hvec_eq, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ F hx₀F)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub, inner_sub_left,
      hx₀_eq, sub_eq_zero] at hsub
    exact hsub
  · intro hx
    have hsub : x -ᵥ x₀ ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan, hvec_eq, Submodule.mem_orthogonal_singleton_iff_inner_left,
        vsub_eq_sub, inner_sub_left, hx, hx₀_eq, sub_self]
    simpa using AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ F hx₀F)

/-- For a full-dimensional convex polytope `K` with `0 ∈ interior K` and a facet `F` exposed by
outward unit normal `u`, the distance from `0` to `affineSpan ℝ F` equals `K.innerSupportFun u`. -/
theorem infDist_zero_affineSpan_eq_inner_of_isFacet [FiniteDimensional ℝ V] {K : ConvexBody V}
    (h0 : (0 : V) ∈ interior (K : Set V)) {F : Set V} (hF : IsFacet (K : Set V) F)
    {u : V} (hu_norm : ‖u‖ = 1) (hF_supp : F = supportFaceSet (K : Set V) u) :
    Metric.infDist (0 : V) (affineSpan ℝ F : Set V) = K.innerSupportFun u := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hc_pos : 0 < K.innerSupportFun u := innerSupportFun_pos_of_zero_mem_interior h0 hu_ne
  have haff : (affineSpan ℝ F : Set V) = {x : V | ⟪x, u⟫ = K.innerSupportFun u} :=
    affineSpan_eq_hyperplane_of_isFacet h0 hF hu_norm hF_supp
  rw [haff]
  have hmem : K.innerSupportFun u • u ∈ {x : V | ⟪x, u⟫ = K.innerSupportFun u} := by
    rw [Set.mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one]
  refine le_antisymm ?_ ?_
  · calc Metric.infDist (0 : V) {x : V | ⟪x, u⟫ = K.innerSupportFun u}
        ≤ dist (0 : V) (K.innerSupportFun u • u) := Metric.infDist_le_dist_of_mem hmem
      _ = K.innerSupportFun u := by
        rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hc_pos.le, hu_norm, mul_one]
  · refine (Metric.le_infDist ⟨_, hmem⟩).mpr fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx
    rw [dist_zero_left]
    have hcs := abs_real_inner_le_norm x u
    rw [hx, hu_norm, mul_one, abs_of_pos hc_pos] at hcs
    exact hcs

end FacetDistance

/-! ### 3. Full-dimensional, subspace, and intrinsic-interior pyramid volume theorems -/

section PyramidTheorems

private lemma isometry_infDist_image {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} (hf : Isometry f) (x : α) (s : Set α) :
    Metric.infDist (f x) (f '' s) = Metric.infDist x s := by
  by_cases hs : s.Nonempty
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hs).mpr fun y hy ↦ ?_
      rw [← hf.dist_eq x y]
      exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem f hy)
    · refine (Metric.le_infDist (hs.image f)).mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hf.dist_eq x y]
      exact Metric.infDist_le_dist_of_mem hy
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Metric.infDist_empty,
      Metric.infDist_empty]

private lemma euclideanHausdorffMeasure_toReal_eq_pyramid_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {P : Set V} (hP : IsPolytope P) (hk : 1 ≤ Module.finrank ℝ V) (h0 : (0 : V) ∈ interior P) :
    (μHE[Module.finrank ℝ V] P).toReal =
      (Module.finrank ℝ V : ℝ)⁻¹ *
        ∑ F ∈ hP.finite_facets.toFinset,
          Metric.infDist (0 : V) (affineSpan ℝ F : Set V) *
            (μHE[Module.finrank ℝ V - 1] F).toReal := by
  classical
  let k : ℕ := Module.finrank ℝ V
  let n : ℕ := k - 1
  have hkn : k = n + 1 := (Nat.sub_add_cancel hk).symm
  have hPne : P.Nonempty := ⟨0, interior_subset h0⟩
  let K : ConvexBody V := ⟨P, hP.convex, hP.isCompact, hPne⟩
  let b : OrthonormalBasis (Fin (n + 1)) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hkn)
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := b.repr
  let P_E : Set (EuclideanSpace ℝ (Fin (n + 1))) := e '' P
  have hP_E_eq_pre : P_E = e.symm ⁻¹' P := by
    ext x
    simp only [P_E, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, e.symm_apply_apply],
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  let K_E : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨P_E, hP.convex.linear_image e.toLinearEquiv.toLinearMap,
      hP.isCompact.image e.continuous, ⟨e 0, 0, interior_subset h0, rfl⟩⟩
  have h0_PE : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K_E : Set _) := by
    change (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior P_E
    rw [hP_E_eq_pre]
    change (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (e.symm.toHomeomorph ⁻¹' P)
    rw [← e.symm.toHomeomorph.preimage_interior, Set.mem_preimage]
    simpa using h0
  obtain ⟨u₀, c₀, hu₀_prop, hP_rep⟩ := hP.eq_iInter_facet_halfspace ⟨0, h0⟩
  let : Fintype {F : Set V // IsFacet P F} := hP.finite_facets.fintype
  have hc₀_eq (F : {F : Set V // IsFacet P F}) : c₀ F = K.innerSupportFun (u₀ F) := by
    obtain ⟨y, hyF⟩ := F.2.nonempty
    have hy_inner := (hu₀_prop F).2.2.2 y hyF
    have hsup_le : K.innerSupportFun (u₀ F) ≤ c₀ F := K.innerSupportFun_le_iff.mpr fun x hx ↦ by
      have hxP : x ∈ P := hx
      rw [hP_rep] at hxP
      exact mem_iInter.mp hxP F
    exact le_antisymm (hy_inner ▸ K.inner_le_innerSupportFun (u₀ F) (F.2.isFace.subset hyF))
      hsup_le
  have hKE_inner (w : V) : K_E.innerSupportFun (e w) = K.innerSupportFun w := by
    simp only [ConvexBody.innerSupportFun_def]
    congr 1
    ext r
    simp only [Set.mem_image, SetLike.mem_coe]
    change (∃ x ∈ P_E, ⟪x, e w⟫ = r) ↔ ∃ y ∈ P, ⟪y, w⟫ = r
    exact ⟨fun ⟨x, ⟨y, hyP, hyx⟩, hxr⟩ ↦ ⟨y, hyP, by rw [← hyx, e.inner_map_map] at hxr; exact hxr⟩,
      fun ⟨y, hyP, hyr⟩ ↦ ⟨e y, ⟨y, hyP, rfl⟩, by rw [e.inner_map_map, hyr]⟩⟩
  let U : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
    Finset.univ.image fun F : {F : Set V // IsFacet P F} ↦ e (u₀ F)
  have hU_unit : ∀ w ∈ U, ‖w‖ = 1 := by
    rintro w hw
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hw
    rw [e.norm_map]
    exact (hu₀_prop F).1
  have hU_rep : (K_E : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ w ∈ U, ⟪x, w⟫ ≤ K_E.innerSupportFun w} := by
    change P_E = {x | ∀ w ∈ U, ⟪x, w⟫ ≤ K_E.innerSupportFun w}
    ext x
    simp only [hP_E_eq_pre, Set.mem_preimage, hP_rep, mem_iInter, Set.mem_ofPred_eq,
      U, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' fun F ↦ ?_
    rw [hKE_inner (u₀ F), ← hc₀_eq F]
    have hinner : ⟪e.symm x, u₀ F⟫ = ⟪x, e (u₀ F)⟫ := by
      rw [← e.inner_map_map (e.symm x) (u₀ F), e.apply_symm_apply]
    rw [hinner]
  have hpyr := Convex.volumeReal_eq_sum_innerSupportFun_mul_facetShadow K_E h0_PE U hU_unit hU_rep
  have hvol_PE : volume.real (K_E : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (μHE[k] P).toReal := by
    change volume.real P_E = (μHE[k] P).toReal
    rw [Measure.real, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (n + 1),
      show P_E = e '' P from rfl, e.isometry.euclideanHausdorffMeasure_image P, ← hkn]
  have hu₀_inj : Function.Injective (fun F : {F : Set V // IsFacet P F} ↦ e (u₀ F)) := by
    intro F₁ F₂ h
    have hu_eq : u₀ F₁ = u₀ F₂ := e.injective h
    have hsupp₁ := (hu₀_prop F₁).2.2.1
    have hsupp₂ := (hu₀_prop F₂).2.2.1
    exact Subtype.ext (by rw [hsupp₁, hsupp₂, hu_eq])
  have hsum_U : ∑ w ∈ U, K_E.innerSupportFun w * volume.real (facetShadow w (K_E : Set _)) =
      ∑ F : {F : Set V // IsFacet P F},
        Metric.infDist (0 : V) (affineSpan ℝ F.1 : Set V) * (μHE[n] F.1).toReal := by
    rw [Finset.sum_image (fun F₁ _ F₂ _ h ↦ hu₀_inj h)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [hKE_inner (u₀ F)]
    have hdist : Metric.infDist (0 : V) (affineSpan ℝ F.1 : Set V) = K.innerSupportFun (u₀ F) :=
      infDist_zero_affineSpan_eq_inner_of_isFacet h0 F.2 (hu₀_prop F).1 (hu₀_prop F).2.2.1
    rw [← hdist]
    congr 1
    have hrank : Module.finrank ℝ (ℝ ∙ e (u₀ F))ᗮ = n := by
      have hu_ne : e (u₀ F) ≠ 0 := by
        intro h0w
        have : ‖e (u₀ F)‖ = 1 := by rw [e.norm_map]; exact (hu₀_prop F).1
        simp [h0w] at this
      have htot := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e (u₀ F))
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at htot
      omega
    have hvol_shadow : volume.real (facetShadow (e (u₀ F)) (K_E : Set _)) =
        (μHE[n] (facetShadow (e (u₀ F)) (K_E : Set _))).toReal := by
      rw [Measure.real, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hrank]
    rw [hvol_shadow]
    congr 1
    let w : EuclideanSpace ℝ (Fin (n + 1)) := e (u₀ F)
    have hw_norm : ‖w‖ = 1 := by rw [e.norm_map]; exact (hu₀_prop F).1
    have hcoe_img : μHE[n] ((Subtype.val : (ℝ ∙ w)ᗮ → EuclideanSpace ℝ (Fin (n + 1))) ''
        facetShadow w (K_E : Set _)) = μHE[n] (facetShadow w (K_E : Set _)) :=
      isometry_subtype_coe.euclideanHausdorffMeasure_image _
    rw [← hcoe_img]
    have himg_eq : ((Subtype.val : (ℝ ∙ w)ᗮ → EuclideanSpace ℝ (Fin (n + 1))) ''
        facetShadow w (K_E : Set _)) =
        (-(K_E.innerSupportFun w • w)) +ᵥ (e '' F.1) := by
      have hsupp_PE : supportFaceSet (K_E : Set _) w = e '' F.1 := by
        change supportFaceSet (e '' P) (e (u₀ F)) = e '' F.1
        rw [supportFaceSet_image_linearIsometryEquiv e P (e (u₀ F)), e.symm_apply_apply,
          ← (hu₀_prop F).2.2.1]
      rw [← hsupp_PE]
      ext z
      simp only [Set.mem_image, mem_facetShadow_convexBody_iff hw_norm, Set.mem_vadd_set,
        vadd_eq_add, mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(y : _) + K_E.innerSupportFun w • w, ⟨hy, ?_⟩, ?_⟩
        · have hy_orth : ⟪(y : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = 0 := by
            rw [real_inner_comm]
            exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          rw [inner_add_left, hy_orth, zero_add, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
        · abel
      · rintro ⟨x, ⟨hxP, hxw⟩, rfl⟩
        have hsub_orth : x - K_E.innerSupportFun w • w ∈ (ℝ ∙ w)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
            inner_sub_left, hxw, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm,
            one_pow, mul_one, sub_self]
        refine ⟨⟨x - K_E.innerSupportFun w • w, hsub_orth⟩, ?_, by simp [sub_eq_add_neg, add_comm]⟩
        change x - K_E.innerSupportFun w • w + K_E.innerSupportFun w • w ∈ (K_E : Set _)
        simpa [sub_add_cancel] using hxP
    rw [himg_eq, measure_vadd, e.isometry.euclideanHausdorffMeasure_image]
  have hsum_toFinset :
      (∑ F : {F : Set V // IsFacet P F},
        Metric.infDist (0 : V) (affineSpan ℝ F.1 : Set V) * (μHE[n] F.1).toReal) =
      ∑ F ∈ hP.finite_facets.toFinset,
        Metric.infDist (0 : V) (affineSpan ℝ F : Set V) * (μHE[n] F).toReal := by
    refine Finset.sum_bij (fun F _ ↦ F.1) (fun F _ ↦ hP.finite_facets.mem_toFinset.mpr F.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun F hF ↦ ⟨⟨F, hP.finite_facets.mem_toFinset.mp hF⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hvol_PE, hsum_U, hsum_toFinset] at hpyr
  have hkn_cast : (n : ℝ) + 1 = (Module.finrank ℝ V : ℝ) := by exact_mod_cast hkn.symm
  change (μHE[Module.finrank ℝ V] P).toReal = _ at hpyr
  simpa [k, n, hkn_cast] using hpyr

/-- **Pyramid volume formula in finite-dimensional real inner product spaces**: for a convex
polytope `P ⊆ V` with `1 ≤ finrank ℝ V` and an interior point `O ∈ interior P`,
`(μHE[finrank ℝ V] P).toReal` equals `(finrank ℝ V : ℝ)⁻¹` times the sum over facets `F` of `P`
of `Metric.infDist O (affineSpan ℝ F : Set V) * (μHE[finrank ℝ V - 1] F).toReal`. -/
theorem euclideanHausdorffMeasure_toReal_eq_pyramid_of_interior {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {P : Set V} (hP : IsPolytope P) (hk : 1 ≤ Module.finrank ℝ V)
    {O : V} (hO : O ∈ interior P) :
    (μHE[Module.finrank ℝ V] P).toReal =
      (Module.finrank ℝ V : ℝ)⁻¹ *
        ∑ F ∈ hP.finite_facets.toFinset,
          Metric.infDist O (affineSpan ℝ F : Set V) *
            (μHE[Module.finrank ℝ V - 1] F).toReal := by
  classical
  let P₀ : Set V := (-O) +ᵥ P
  have hP₀ : IsPolytope P₀ := by
    rw [show P₀ = (fun x ↦ x + (-O)) '' P by
      ext y
      simp only [P₀, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩⟩]
    exact hP.translate (-O)
  have h0 : (0 : V) ∈ interior P₀ := by
    rw [show P₀ = (-O) +ᵥ P from rfl, interior_vadd]
    exact ⟨O, hO, by simp⟩
  have hpyr₀ := euclideanHausdorffMeasure_toReal_eq_pyramid_zero hP₀ hk h0
  have hvolP : μHE[Module.finrank ℝ V] P₀ = μHE[Module.finrank ℝ V] P := by
    change μHE[Module.finrank ℝ V] ((-O) +ᵥ P) = μHE[Module.finrank ℝ V] P
    exact measure_vadd _ (-O) P
  rw [hvolP] at hpyr₀
  rw [hpyr₀]
  congr 1
  refine Finset.sum_bij (fun F₀ _ ↦ O +ᵥ F₀) (fun F₀ hF₀ ↦ ?_) ?_ ?_ (fun F₀ _ ↦ ?_)
  · rw [hP.finite_facets.mem_toFinset]
    have hF₀' : IsFacet P₀ F₀ := hP₀.finite_facets.mem_toFinset.mp hF₀
    rw [show P = O +ᵥ P₀ by simp [P₀, vadd_vadd]]
    exact (isFacet_vadd O P₀ F₀).mpr hF₀'
  · intro F₁ _ F₂ _ h
    simpa [vadd_vadd] using congrArg ((-O) +ᵥ ·) h
  · intro F hF
    have hF' : IsFacet P F := hP.finite_facets.mem_toFinset.mp hF
    refine ⟨(-O) +ᵥ F, hP₀.finite_facets.mem_toFinset.mpr ?_, by simp [vadd_vadd]⟩
    exact (isFacet_vadd (-O) P F).mpr hF'
  · have haff_eq : (affineSpan ℝ (O +ᵥ F₀) : Set V) = O +ᵥ (affineSpan ℝ F₀ : Set V) := by
      have himg : (AffineEquiv.constVAdd ℝ V O) '' (F₀ : Set V) = O +ᵥ F₀ := rfl
      have hspan := AffineSubspace.map_span (AffineEquiv.constVAdd ℝ V O).toAffineMap F₀
      rw [← himg]
      change (affineSpan ℝ ((AffineEquiv.constVAdd ℝ V O).toAffineMap '' F₀) : Set V) = _
      rw [← hspan]
      rfl
    have hdist_eq : Metric.infDist (0 : V) (affineSpan ℝ F₀ : Set V) =
        Metric.infDist O (affineSpan ℝ (O +ᵥ F₀) : Set V) := by
      rw [haff_eq]
      have himg : (fun x : V ↦ O + x) '' (affineSpan ℝ F₀ : Set V) =
          O +ᵥ (affineSpan ℝ F₀ : Set V) := rfl
      have hiso : Isometry (fun x : V ↦ O + x) := Isometry.of_dist_eq fun x y ↦ dist_add_left O x y
      have h := isometry_infDist_image hiso 0 (affineSpan ℝ F₀ : Set V)
      rw [add_zero, himg] at h
      exact h.symm
    rw [hdist_eq, measure_vadd]

/-- **Pyramid volume formula in a `k`-dimensional linear subspace**: if `U ≤ E` has dimension
`k ≥ 1`, `P ⊆ U` is a convex polytope, and `O ∈ U` has `⟨O, hOU⟩ ∈ interior (U.subtype ⁻¹' P)`,
then `(μHE[k] P).toReal` equals `(k : ℝ)⁻¹` times the sum over facets `F` of `P` of
`Metric.infDist O (affineSpan ℝ F : Set E) * (μHE[k - 1] F).toReal`. -/
theorem euclideanHausdorffMeasure_toReal_eq_pyramid_submodule {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (U : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k) (hU : Module.finrank ℝ U = k)
    {P : Set E} (hP : IsPolytope P) (hPU : P ⊆ U)
    {O : E} (hOU : O ∈ U) (hOint : (⟨O, hOU⟩ : U) ∈ interior (U.subtype ⁻¹' P)) :
    (μHE[k] P).toReal =
      (k : ℝ)⁻¹ *
        ∑ F ∈ hP.finite_facets.toFinset,
          Metric.infDist O (affineSpan ℝ F : Set E) * (μHE[k - 1] F).toReal := by
  classical
  let P_U : Set U := U.subtype ⁻¹' P
  have hP_U : IsPolytope P_U := hP.isPolytope_preimage_submodule hPU
  have hP_img : U.subtype '' P_U = P := by
    ext x
    simp only [P_U, Set.mem_image, Set.mem_preimage, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨y, _, hyP, hyx⟩ ↦ hyx ▸ hyP, fun hx ↦ ⟨x, hPU hx, hx, rfl⟩⟩
  have hpyr_U := euclideanHausdorffMeasure_toReal_eq_pyramid_of_interior hP_U (hU ▸ hk) hOint
  rw [hU] at hpyr_U
  have hvolP : μHE[k] P = μHE[k] P_U := by
    rw [← hP_img]
    exact isometry_subtype_coe.euclideanHausdorffMeasure_image P_U
  rw [hvolP, hpyr_U]
  congr 1
  refine Finset.sum_bij (fun F_U _ ↦ U.subtype '' F_U) (fun F_U hF_U ↦ ?_) ?_ ?_ (fun F_U hF_U ↦ ?_)
  · have hF_U' : IsFacet P_U F_U := hP_U.finite_facets.mem_toFinset.mp hF_U
    have hpre : U.subtype ⁻¹' (U.subtype '' F_U) = F_U :=
      Subtype.coe_injective.preimage_image F_U
    have hsub : U.subtype '' F_U ⊆ U := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    rw [hP.finite_facets.mem_toFinset]
    change IsFacet P (U.subtype '' F_U)
    rw [← isFacet_preimage_submodule_iff hPU hsub, hpre]
    exact hF_U'
  · intro F₁ _ F₂ _ h
    exact Subtype.coe_injective.image_injective h
  · intro F hF
    have hF' : IsFacet P F := hP.finite_facets.mem_toFinset.mp hF
    have hFU : F ⊆ U := hF'.isFace.subset.trans hPU
    have himg : U.subtype '' (U.subtype ⁻¹' F) = F := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨y, _, hyF, hyx⟩ ↦ hyx ▸ hyF, fun hx ↦ ⟨x, hFU hx, hx, rfl⟩⟩
    refine ⟨U.subtype ⁻¹' F, hP_U.finite_facets.mem_toFinset.mpr
      ((isFacet_preimage_submodule_iff hPU hFU).mpr hF'), himg⟩
  · have haff : (affineSpan ℝ (U.subtype '' F_U) : Set E) =
        U.subtype '' (affineSpan ℝ F_U : Set U) := by
      change (affineSpan ℝ (U.subtype.toAffineMap '' F_U) : Set E) =
        U.subtype.toAffineMap '' (affineSpan ℝ F_U : Set U)
      exact (AffineSubspace.map_span U.subtype.toAffineMap F_U).symm ▸ rfl
    have hdist : Metric.infDist (⟨O, hOU⟩ : U) (affineSpan ℝ F_U : Set U) =
        Metric.infDist O (affineSpan ℝ (U.subtype '' F_U) : Set E) := by
      rw [haff]
      exact (isometry_infDist_image isometry_subtype_coe ⟨O, hOU⟩
        (affineSpan ℝ F_U : Set U)).symm
    have hvolF : μHE[k - 1] F_U = μHE[k - 1] (U.subtype '' F_U) :=
      (isometry_subtype_coe.euclideanHausdorffMeasure_image F_U).symm
    rw [hdist, hvolF]

/-- **Intrinsic-interior pyramid volume formula**: for any convex polytope `P` of affine
dimension `k = affineDim P ≥ 1` in a finite-dimensional real inner product space `E`, and any
relative interior point `O ∈ intrinsicInterior ℝ P`,
`(μHE[affineDim P] P).toReal` equals `(affineDim P : ℝ)⁻¹` times the sum over facets `F` of `P`
of `Metric.infDist O (affineSpan ℝ F : Set E) * (μHE[affineDim P - 1] F).toReal`. -/
theorem euclideanHausdorffMeasure_toReal_eq_pyramid {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : IsPolytope P) (hdim : 1 ≤ affineDim P)
    {O : E} (hO : O ∈ intrinsicInterior ℝ P) :
    (μHE[affineDim P] P).toReal =
      (affineDim P : ℝ)⁻¹ *
        ∑ F ∈ hP.finite_facets.toFinset,
          Metric.infDist O (affineSpan ℝ F : Set E) *
            (μHE[affineDim P - 1] F).toReal := by
  classical
  let k : ℕ := affineDim P
  let P₀ : Set E := (-O) +ᵥ P
  let U : Submodule ℝ E := (affineSpan ℝ P).direction
  have hOP : O ∈ P := intrinsicInterior_subset hO
  have hP₀ : IsPolytope P₀ := by
    rw [show P₀ = (fun x ↦ x + (-O)) '' P by
      ext y
      simp only [P₀, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩⟩]
    exact hP.translate (-O)
  have hP₀U : P₀ ⊆ U := by
    rintro _ ⟨x, hxP, rfl⟩
    change -O + x ∈ (affineSpan ℝ P).direction
    rw [add_comm, ← sub_eq_add_neg, ← vsub_eq_sub, direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hxP hOP
  have hU_dim : Module.finrank ℝ U = k :=
    (affineDim_eq_finrank_direction_affineSpan P).symm
  have h0int : (0 : U) ∈ interior (U.subtype ⁻¹' P₀) := by
    have hnhds := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hO
    have heq : {v : U | O + (v : E) ∈ P} = U.subtype ⁻¹' P₀ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Submodule.coe_subtype, P₀,
        Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun hv ↦ ⟨O + v, hv, by abel⟩, fun ⟨x, hxP, hxv⟩ ↦ by
        have hx : x = O + (v : E) := by
          calc x = O + (-O + x) := by abel
            _ = O + (v : E) := by rw [hxv]
        rwa [← hx]⟩
    rw [heq] at hnhds
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have hpyr₀ := euclideanHausdorffMeasure_toReal_eq_pyramid_submodule U hdim hU_dim hP₀ hP₀U
    U.zero_mem h0int
  have hvolP : μHE[k] P₀ = μHE[k] P := by
    change μHE[k] ((-O) +ᵥ P) = μHE[k] P
    exact measure_vadd _ (-O) P
  rw [hvolP] at hpyr₀
  rw [show affineDim P = k from rfl, hpyr₀]
  congr 1
  refine Finset.sum_bij (fun F₀ _ ↦ O +ᵥ F₀) (fun F₀ hF₀ ↦ ?_) ?_ ?_ (fun F₀ _ ↦ ?_)
  · rw [hP.finite_facets.mem_toFinset]
    have hF₀' : IsFacet P₀ F₀ := hP₀.finite_facets.mem_toFinset.mp hF₀
    rw [show P = O +ᵥ P₀ by simp [P₀, vadd_vadd]]
    exact (isFacet_vadd O P₀ F₀).mpr hF₀'
  · intro F₁ _ F₂ _ h
    simpa [vadd_vadd] using congrArg ((-O) +ᵥ ·) h
  · intro F hF
    have hF' : IsFacet P F := hP.finite_facets.mem_toFinset.mp hF
    refine ⟨(-O) +ᵥ F, hP₀.finite_facets.mem_toFinset.mpr ?_, by simp [vadd_vadd]⟩
    exact (isFacet_vadd (-O) P F).mpr hF'
  · have haff_eq : (affineSpan ℝ (O +ᵥ F₀) : Set E) = O +ᵥ (affineSpan ℝ F₀ : Set E) := by
      have himg : (AffineEquiv.constVAdd ℝ E O) '' (F₀ : Set E) = O +ᵥ F₀ := rfl
      have hspan := AffineSubspace.map_span (AffineEquiv.constVAdd ℝ E O).toAffineMap F₀
      rw [← himg]
      change (affineSpan ℝ ((AffineEquiv.constVAdd ℝ E O).toAffineMap '' F₀) : Set E) = _
      rw [← hspan]
      rfl
    have hdist_eq : Metric.infDist (0 : E) (affineSpan ℝ F₀ : Set E) =
        Metric.infDist O (affineSpan ℝ (O +ᵥ F₀) : Set E) := by
      rw [haff_eq]
      have himg : (fun x : E ↦ O + x) '' (affineSpan ℝ F₀ : Set E) =
          O +ᵥ (affineSpan ℝ F₀ : Set E) := rfl
      have hiso : Isometry (fun x : E ↦ O + x) := Isometry.of_dist_eq fun x y ↦ dist_add_left O x y
      have h := isometry_infDist_image hiso 0 (affineSpan ℝ F₀ : Set E)
      rw [add_zero, himg] at h
      exact h.symm
    rw [hdist_eq, measure_vadd]

end PyramidTheorems

/-! ### 4. Concrete witness in a proper 2-dimensional subspace of ℝ³ -/

section Witness

private def symmSquareFin3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 = 0}

private lemma symmSquareFin3_eq_convexHull :
    symmSquareFin3 = convexHull ℝ
      (({WithLp.toLp 2 ![-1, -1, 0], WithLp.toLp 2 ![-1, 1, 0],
         WithLp.toLp 2 ![1, -1, 0], WithLp.toLp 2 ![1, 1, 0]} :
        Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro x ⟨hx0, hx1, hx2⟩
    let a : ℝ := (1 - x 0) / 2
    let b : ℝ := (1 + x 0) / 2
    let c : ℝ := (1 - x 1) / 2
    let d : ℝ := (1 + x 1) / 2
    have ha : 0 ≤ a := by dsimp [a]; linarith [hx0.2]
    have hb : 0 ≤ b := by dsimp [b]; linarith [hx0.1]
    have hc : 0 ≤ c := by dsimp [c]; linarith [hx1.2]
    have hd : 0 ≤ d := by dsimp [d]; linarith [hx1.1]
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hcd : c + d = 1 := by dsimp [c, d]; ring
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ), -1, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ), 1, 0]
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), -1, 0]
    let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, 0]
    let sL : EuclideanSpace ℝ (Fin 3) := c • p₀ + d • p₁
    let sR : EuclideanSpace ℝ (Fin 3) := c • q₀ + d • q₁
    have hsL : sL ∈ convexHull ℝ ({p₀, p₁, q₀, q₁} : Set _) :=
      (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp [p₀]))
        (subset_convexHull ℝ _ (by simp [p₁])) hc hd hcd
    have hsR : sR ∈ convexHull ℝ ({p₀, p₁, q₀, q₁} : Set _) :=
      (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp [q₀]))
        (subset_convexHull ℝ _ (by simp [q₁])) hc hd hcd
    have hx_eq : x = a • sL + b • sR := by
      ext i
      fin_cases i
      · change x 0 = a * (c * (-1) + d * (-1)) + b * (c * 1 + d * 1)
        dsimp [a, b, c, d]
        linarith
      · change x 1 = a * (c * (-1) + d * 1) + b * (c * (-1) + d * 1)
        dsimp [a, b, c, d]
        linarith
      · change x 2 = a * (c * 0 + d * 0) + b * (c * 0 + d * 0)
        linarith [hx2]
    rw [hx_eq]
    simpa [Finset.coe_insert, Finset.coe_singleton] using (convex_convexHull ℝ _) hsL hsR ha hb hab
  · rintro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [symmSquareFin3, Set.mem_Icc]
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_Icc (-1 : ℝ) 1 hx.1 hy.1 ha hb hab,
      convex_Icc (-1 : ℝ) 1 hx.2.1 hy.2.1 ha hb hab, ?_⟩
    simp [hx.2.2, hy.2.2]

/-- Positive subspace witness: for the symmetric square `[-1, 1]^2 × {0}` sitting in the
`2`-dimensional coordinate hyperplane `{x | x 2 = 0}` of `ℝ³`, both sides of the pyramid volume
formula evaluate to `4` (and `k = 2 < 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3))`). -/
theorem euclideanHausdorffMeasure_toReal_symmSquare_fin3 :
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.projₗ (2 : Fin 3))
    let P : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 = 0}
    ∃ (hP : IsPolytope P), Module.finrank ℝ U = 2 ∧
      P ⊆ U ∧ (0 : U) ∈ interior (U.subtype ⁻¹' P) ∧
      (μHE[2] P).toReal = 4 ∧
      (2 : ℝ)⁻¹ * ∑ F ∈ hP.finite_facets.toFinset,
        Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) (affineSpan ℝ F : Set _) *
          (μHE[1] F).toReal = 4 := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.projₗ (2 : Fin 3))
  let P : Set (EuclideanSpace ℝ (Fin 3)) := symmSquareFin3
  have hP : IsPolytope P := ⟨_, symmSquareFin3_eq_convexHull.symm⟩
  have hPU : P ⊆ U := fun x hx ↦ by
    change x 2 = 0
    exact hx.2.2
  have hU : Module.finrank ℝ U = 2 := by
    have hsurj : Function.Surjective (EuclideanSpace.projₗ (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := fun r ↦
      ⟨EuclideanSpace.single 2 r, by simp⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker
      (EuclideanSpace.projₗ (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self,
      finrank_euclideanSpace_fin] at hnull
    change 1 + Module.finrank ℝ U = 3 at hnull
    omega
  have h0 : (0 : U) ∈ interior (U.subtype ⁻¹' P) := by
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨(1 : ℝ), zero_lt_one, ?_⟩)
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    change ‖y.1‖ < 1 at hy
    have hcoord (i : Fin 3) : |y.1 i| ≤ 1 := by
      have h := PiLp.norm_apply_le y.1 i
      rw [Real.norm_eq_abs] at h
      exact h.trans hy.le
    refine ⟨?_, ?_, ?_⟩
    · exact abs_le.mp (hcoord 0)
    · exact abs_le.mp (hcoord 1)
    · exact y.2
  have hvol4 : (μHE[2] P).toReal = 4 := by
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![x 0, x 1, 0]
    have hf_iso : Isometry f := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      change √(dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2 + dist (0 : ℝ) 0 ^ 2) =
        √(dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2)
      simp
    let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}
    have hP_img : P = f '' Q₂ := by
      ext y
      simp only [P, symmSquareFin3, Set.mem_ofPred_eq, Set.mem_image, Q₂, f]
      constructor
      · rintro ⟨hy0, hy1, hy2⟩
        refine ⟨WithLp.toLp 2 ![y 0, y 1], ⟨by simpa using hy0, by simpa using hy1⟩, ?_⟩
        ext i; fin_cases i <;> simp [hy2]
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact ⟨hx0, hx1, rfl⟩
    have hQ₂_vol : (μHE[2] Q₂).toReal = 4 := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← Measure.real]
      have hp :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv
          (Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1))
      have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
          Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1) = Q₂ := by
        ext x
        simp only [Set.mem_preimage, MeasurableEquiv.toLp_symm_apply, Set.mem_Icc, Pi.le_def,
          Fin.forall_fin_two, Q₂, Set.mem_ofPred_eq]
        tauto
      rw [Measure.real, ← hpre, hp, Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
      norm_num [Fin.prod_univ_two]
    rw [hP_img, hf_iso.euclideanHausdorffMeasure_image, hQ₂_vol]
  have hpyr := euclideanHausdorffMeasure_toReal_eq_pyramid_submodule U (by omega : 1 ≤ 2)
    hU hP hPU U.zero_mem h0
  dsimp only [Nat.reduceSub] at hpyr
  rw [Nat.cast_ofNat] at hpyr
  exact ⟨hP, hU, hPU, h0, hvol4, hpyr.symm.trans hvol4⟩

end Witness

end Convex
