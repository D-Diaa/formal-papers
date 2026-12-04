module

public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Convex.PolytopeTriangulation.Basic
public import TauCeti.Geometry.Convex.FullSimplex

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Polytope Boundary Triangulations and Star-Body Radial Sphere Homeomorphisms

This module develops simplicial triangulations of the topological boundary `frontier Q` of any
full-dimensional convex polytope `Q`
(`Convex.exists_boundary_simplicialTriangulation_of_isPolytope`) and constructs the canonical
radial homeomorphism `Metric.sphere (0 : E) 1 ≃ₜ frontier L` for any star body `L`
(`Convex.IsStarBody.frontierHomeomorphUnitSphere`), bridging convex polytopes to star bodies
(`Convex.IsCompact.isStarBody_of_convex_zero_mem_interior`):

- **Boundary simplicial triangulations**: for any polytope `Q` with `(interior Q).Nonempty` in a
  finite-dimensional real normed space of dimension `d ≥ 1`, `frontier Q` is the union of the facets
  of `Q` (`Convex.IsPolytope.frontier_eq_biUnion_isFacet`), and restricting a coherent pulling
  triangulation of `Q` to its facets gives a boundary triangulation `ℬ` of `(d - 1)`-simplices
  covering `frontier Q`, meeting along shared vertex faces inside their intrinsic frontiers, and
  containing every vertex of `Q`.
- **Star-body frontier homeomorphisms**: using `radialScaleFromBall L` and `radialScaleToBall L`
  from `PaperLib.Geometry.Convex.StarBody`, every star body `L` admits an ambient radial
  homeomorphism `Convex.IsStarBody.radialScaleHomeomorph : E ≃ₜ E` carrying the closed unit ball
  onto `L` and the unit sphere onto `frontier L`
  (`Convex.IsStarBody.radialScaleFromBall_mem_frontier_iff`,
  `Convex.IsStarBody.frontierHomeomorphUnitSphere`), with `@[simp]` evaluation lemmas
  `coe_frontierHomeomorphUnitSphere_apply` and `coe_frontierHomeomorphUnitSphere_symm_apply`.
- **Polytope–star-body bridge**: every compact convex set containing `0` in its interior is a star
  body (`Convex.IsCompact.isStarBody_of_convex_zero_mem_interior`), yielding a homeomorphism from
  `Metric.sphere (0 : E) 1` onto `frontier Q` for any polytope `Q` with nonempty interior
  (`Convex.IsPolytope.frontierHomeomorphUnitSphereOfMemInterior`).
- **Concrete witnesses**: explicit 3-edge boundary triangulation of `TauCeti.fullSimplex 2`,
  3-dimensional boundary triangulation of `TauCeti.fullSimplex 3`, radial sphere homeomorphism for a
  centered translate of `TauCeti.fullSimplex 2`, and a negative non-simplicial
  intersecting-triangles witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.IsPolytope.frontier_eq_biUnion_isFacet`,
  `Convex.exists_boundary_simplicialTriangulation_of_isPolytope`.
- `Convex.IsStarBody.radialScaleHomeomorph`,
  `Convex.IsStarBody.radialScaleFromBall_mem_frontier_iff`,
  `Convex.IsStarBody.radialScaleToBall_mem_sphere_iff`,
  `Convex.IsStarBody.frontierHomeomorphUnitSphere`,
  `Convex.IsStarBody.coe_frontierHomeomorphUnitSphere_apply`,
  `Convex.IsStarBody.coe_frontierHomeomorphUnitSphere_symm_apply`.
- `Convex.IsCompact.isStarBody_of_convex_zero_mem_interior`,
  `Convex.IsPolytope.frontierHomeomorphUnitSphereOfMemInterior`,
  `Convex.IsPolytope.nonempty_frontierHomeomorphUnitSphere`.
- `Convex.exists_boundary_triangulation_fullSimplex_two`,
  `Convex.exists_boundary_triangulation_fullSimplex_three`,
  `Convex.nonempty_sphere_homeomorph_frontier_fullSimplex_two`,
  `Convex.exists_not_boundary_triangulation_euclidean_two`.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped Pointwise

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Boundary simplicial triangulations of full-dimensional polytopes -/

section BoundaryTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineSpan_eq_top_of_interior_nonempty {Q : Set E} (hQint : (interior Q).Nonempty) :
    affineSpan ℝ Q = ⊤ :=
  top_le_iff.mp ((isOpen_interior.affineSpan_eq_top hQint).symm.le.trans
    (affineSpan_mono ℝ interior_subset))

private lemma intrinsicInterior_eq_interior_of_nonempty {Q : Set E}
    (hQint : (interior Q).Nonempty) : intrinsicInterior ℝ Q = interior Q := by
  have htop := affineSpan_eq_top_of_interior_nonempty hQint
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, htop, mem_interior_iff_mem_nhds]
  simp

private lemma extremePoint_notMem_interior {Q : Set E} [Nontrivial E] {v : E}
    (hv : v ∈ Q.extremePoints ℝ) : v ∉ interior Q := by
  intro hvint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hvint
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : E := (r / (2 * ‖w‖)) • w
  have hu_ne : u ≠ 0 := smul_ne_zero (div_pos hr (by positivity)).ne' hw
  have hu_norm : ‖u‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
    calc r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  have hplus : v + u ∈ Q := interior_subset <| hball <| by
    simpa [Metric.mem_ball, dist_eq_norm] using hu_norm
  have hminus : v - u ∈ Q := interior_subset <| hball <| by
    simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hu_norm
  have hseg : v ∈ openSegment ℝ (v - u) (v + u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : v - u = v := hv.2 hminus hplus hseg
  exact hu_ne (by calc u = v - (v - u) := by abel
    _ = v - v := by rw [heq]
    _ = 0 := sub_self v)

variable [FiniteDimensional ℝ E]

/-- For a convex polytope `Q` with nonempty interior in a finite-dimensional real normed space, the
topological boundary `frontier Q` equals the union of all facets of `Q`. -/
theorem IsPolytope.frontier_eq_biUnion_isFacet {Q : Set E} (hQ : IsPolytope Q)
    (hQint : (interior Q).Nonempty) : frontier Q = ⋃ F ∈ {F : Set E | IsFacet Q F}, F := by
  have hint_eq := intrinsicInterior_eq_interior_of_nonempty hQint
  rw [hQ.isCompact.isClosed.frontier_eq]
  refine Subset.antisymm (fun x ⟨hxQ, hxnot⟩ ↦ ?_) (iUnion₂_subset fun F hF x hxF ↦ ?_)
  · have hMne : minimalFace Q x ≠ Q := fun hMQ ↦ by
      have hxint := mem_intrinsicInterior_minimalFace hQ hxQ
      rw [hMQ, hint_eq] at hxint
      exact hxnot hxint
    obtain ⟨F, hFfac, hMF⟩ := exists_isFacet_superset hQ (isFace_minimalFace hQ hxQ)
      (minimalFace_nonempty Q x) hMne
    exact mem_iUnion₂.mpr ⟨F, hFfac, hMF (mem_minimalFace Q x)⟩
  · refine ⟨hF.isFace.subset hxF, fun hxint ↦ hF.ne ?_⟩
    exact _root_.IsExposed.eq_of_mem_intrinsicInterior hF.isFace hxF (hint_eq.symm ▸ hxint)

/-- **Boundary simplicial triangulation of a full-dimensional polytope**: every convex polytope
`Q` with `(interior Q).Nonempty` in a finite-dimensional real normed space of dimension `d ≥ 1`
admits a finite family `ℬ` of `(d - 1)`-simplices (each of `Module.finrank ℝ E` vertices in
`Q.extremePoints ℝ`) covering `frontier Q`, intersecting along shared vertex hulls inside their
intrinsic frontiers, and using all extreme points of `Q` as vertices. -/
theorem exists_boundary_simplicialTriangulation_of_isPolytope
    (hdim : 1 ≤ Module.finrank ℝ E) {Q : Set E}
    (hQ : IsPolytope Q) (hQint : (interior Q).Nonempty) :
    ∃ ℬ : Finset (Finset E),
      (∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
        (V : Set E) ⊆ Q.extremePoints ℝ ∧ V.card = Module.finrank ℝ E) ∧
      (⋃ V ∈ ℬ, convexHull ℝ (V : Set E)) = frontier Q ∧
      (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
        convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
          convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) ∧
      (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ, V₁ ≠ V₂ →
        convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) ⊆
          intrinsicFrontier ℝ (convexHull ℝ (V₁ : Set E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (V₂ : Set E))) ∧
      Q.extremePoints ℝ ⊆ ⋃ V ∈ ℬ, (V : Set E) := by
  classical
  have hQne : Q.Nonempty := hQint.mono interior_subset
  have hQdim : affineDim Q = Module.finrank ℝ E := by
    rw [affineDim_def, ← direction_affineSpan, affineSpan_eq_top_of_interior_nonempty hQint,
      AffineSubspace.direction_top, finrank_top]
  obtain ⟨tri, htri_sub, _, _, htri_coher⟩ :=
    exists_coherent_face_simplicialSubdivisions_of_isPolytope hQ
  let facetsFin : Finset (Set E) := hQ.nonemptyFacesFinset.filter (IsFacet Q)
  let ℬ : Finset (Finset E) := facetsFin.biUnion tri
  have hℬ_mem {V : Finset E} :
      V ∈ ℬ ↔ ∃ F : Set E, IsFacet Q F ∧ V ∈ tri F := by
    simp only [ℬ, facetsFin, Finset.mem_biUnion, Finset.mem_filter, hQ.mem_nonemptyFacesFinset_iff]
    exact ⟨fun ⟨F, ⟨_, hF⟩, hV⟩ ↦ ⟨F, hF, hV⟩,
      fun ⟨F, hF, hV⟩ ↦ ⟨F, ⟨⟨hF.isFace, hF.nonempty⟩, hF⟩, hV⟩⟩
  refine ⟨ℬ, fun V hV ↦ ?_, ?_, fun V₁ h₁ V₂ h₂ ↦ ?_, fun V₁ h₁ V₂ h₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_,
    fun v hv ↦ ?_⟩
  · obtain ⟨F, hF, hVF⟩ := hℬ_mem.mp hV
    obtain ⟨hsub, hcard⟩ := htri_sub F hF.isFace hF.nonempty
    have hFdim : affineDim F + 1 = Module.finrank ℝ E := by
      have := hF.finrank_vectorSpan
      rw [← affineDim_def, ← affineDim_def, hQdim] at this
      exact this
    exact ⟨hsub.nonempty_of_mem hVF, hsub.affineIndependent_of_mem hVF,
      (hsub.subset_extremePoints_of_mem hVF).trans (hF.isFace.extremePoints_eq ▸ inter_subset_left),
      (hcard V hVF).trans hFdim⟩
  · rw [hQ.frontier_eq_biUnion_isFacet hQint]
    ext x
    simp only [mem_iUnion, exists_prop, hℬ_mem]
    constructor
    · rintro ⟨V, ⟨F, hF, hVF⟩, hxV⟩
      exact ⟨F, hF, (htri_sub F hF.isFace hF.nonempty).1.subset_of_mem hVF hxV⟩
    · rintro ⟨F, hF, hxF⟩
      obtain ⟨V, hVF, hxV⟩ :=
        mem_iUnion₂.mp ((htri_sub F hF.isFace hF.nonempty).1.biUnion_eq.symm ▸ hxF)
      exact ⟨V, ⟨F, hF, hVF⟩, hxV⟩
  · obtain ⟨F₁, hF₁, hV₁⟩ := hℬ_mem.mp h₁
    obtain ⟨F₂, hF₂, hV₂⟩ := hℬ_mem.mp h₂
    exact htri_coher F₁ F₂ hF₁.isFace hF₁.nonempty hF₂.isFace hF₂.nonempty V₁ hV₁ V₂ hV₂
  · obtain ⟨F₁, hF₁, hV₁⟩ := hℬ_mem.mp h₁
    obtain ⟨F₂, hF₂, hV₂⟩ := hℬ_mem.mp h₂
    have hinter := htri_coher F₁ F₂ hF₁.isFace hF₁.nonempty hF₂.isFace hF₂.nonempty V₁ hV₁ V₂ hV₂
    have hx_inter : x ∈ convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E)) := hinter ▸ ⟨hx₁, hx₂⟩
    have hV₁_ind := (htri_sub F₁ hF₁.isFace hF₁.nonempty).1.affineIndependent_of_mem hV₁
    have hV₂_ind := (htri_sub F₂ hF₂.isFace hF₂.nonempty).1.affineIndependent_of_mem hV₂
    have hF₁dim : affineDim F₁ + 1 = Module.finrank ℝ E := by
      have := hF₁.finrank_vectorSpan; rwa [← affineDim_def, ← affineDim_def, hQdim] at this
    have hF₂dim : affineDim F₂ + 1 = Module.finrank ℝ E := by
      have := hF₂.finrank_vectorSpan; rwa [← affineDim_def, ← affineDim_def, hQdim] at this
    have hcard₁ : V₁.card = Module.finrank ℝ E :=
      ((htri_sub F₁ hF₁.isFace hF₁.nonempty).2 V₁ hV₁).trans hF₁dim
    have hcard₂ : V₂.card = Module.finrank ℝ E :=
      ((htri_sub F₂ hF₂.isFace hF₂.nonempty).2 V₂ hV₂).trans hF₂dim
    have hnot₁ : x ∉ intrinsicInterior ℝ (convexHull ℝ (V₁ : Set E)) := fun hxint ↦ by
      have hset : (V₁ : Set E) ∩ (V₂ : Set E) = Subtype.val '' {v : V₁ | (v : E) ∈ V₂} := by
        ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_image]
        exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz1⟩, hz2, rfl⟩, fun ⟨⟨_, hv1⟩, hv2, h⟩ ↦ h ▸ ⟨hv1, hv2⟩⟩
      have huniv := hV₁_ind.eq_univ_of_mem_intrinsicInterior_convexHull
        (by simpa [Subtype.range_coe] using hxint) (hset ▸ hx_inter)
      have hsub : V₁ ⊆ V₂ := fun z hz ↦ by
        have : (⟨z, hz⟩ : V₁) ∈ {v : V₁ | (v : E) ∈ V₂} := huniv ▸ Set.mem_univ _
        exact this
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂]))
    have hnot₂ : x ∉ intrinsicInterior ℝ (convexHull ℝ (V₂ : Set E)) := fun hxint ↦ by
      have hset : (V₁ : Set E) ∩ (V₂ : Set E) = Subtype.val '' {v : V₂ | (v : E) ∈ V₁} := by
        ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_image]
        exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz2⟩, hz1, rfl⟩, fun ⟨⟨_, hv2⟩, hv1, h⟩ ↦ h ▸ ⟨hv1, hv2⟩⟩
      have huniv := hV₂_ind.eq_univ_of_mem_intrinsicInterior_convexHull
        (by simpa [Subtype.range_coe] using hxint) (hset ▸ hx_inter)
      have hsub : V₂ ⊆ V₁ := fun z hz ↦ by
        have : (⟨z, hz⟩ : V₂) ∈ {v : V₂ | (v : E) ∈ V₁} := huniv ▸ Set.mem_univ _
        exact this
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂])).symm
    have hcl₁ : IsClosed (convexHull ℝ (V₁ : Set E)) := V₁.finite_toSet.isClosed_convexHull ℝ
    have hcl₂ : IsClosed (convexHull ℝ (V₂ : Set E)) := V₂.finite_toSet.isClosed_convexHull ℝ
    exact ⟨(hcl₁.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ ⟨hx₁, hnot₁⟩,
      (hcl₂.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ ⟨hx₂, hnot₂⟩⟩
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hvfr : v ∈ frontier Q := by
      rw [hQ.isCompact.isClosed.frontier_eq]
      exact ⟨hv.1, extremePoint_notMem_interior hv⟩
    rw [hQ.frontier_eq_biUnion_isFacet hQint] at hvfr
    obtain ⟨F, hF, hvF⟩ := mem_iUnion₂.mp hvfr
    have hv_extF : v ∈ F.extremePoints ℝ := hF.isFace.extremePoints_eq ▸ ⟨hv, hvF⟩
    obtain ⟨V, hVF, hvV⟩ :=
      mem_iUnion₂.mp ((htri_sub F hF.isFace hF.nonempty).1.extremePoints_subset_biUnion hv_extF)
    exact mem_iUnion₂.mpr ⟨V, hℬ_mem.mpr ⟨F, hF, hVF⟩, hvV⟩

end BoundaryTriangulation

/-! ### 2. Radial frontier homeomorphism for star bodies and convex bodies -/

section StarBodyFrontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsStarBody

variable {L : Set E}

/-- The ambient radial homeomorphism `E ≃ₜ E` determined by a star body `L`, mapping the closed
unit ball onto `L` and the unit sphere onto `frontier L`. -/
noncomputable def radialScaleHomeomorph (hL : IsStarBody L) : E ≃ₜ E where
  toFun := radialScaleFromBall L
  invFun := radialScaleToBall L
  left_inv := hL.radialScaleToBall_radialScaleFromBall
  right_inv := hL.radialScaleFromBall_radialScaleToBall
  continuous_toFun := hL.continuous_radialScaleFromBall
  continuous_invFun := hL.continuous_radialScaleToBall

@[simp, grind =]
theorem radialScaleHomeomorph_apply (hL : IsStarBody L) (x : E) :
    hL.radialScaleHomeomorph x = radialScaleFromBall L x := rfl

@[simp, grind =]
theorem radialScaleHomeomorph_symm_apply (hL : IsStarBody L) (y : E) :
    hL.radialScaleHomeomorph.symm y = radialScaleToBall L y := rfl

/-- `radialScaleHomeomorph` maps the closed unit ball onto `L`. -/
theorem image_radialScaleHomeomorph_closedBall (hL : IsStarBody L) :
    hL.radialScaleHomeomorph '' closedBall (0 : E) 1 = L := by
  refine Subset.antisymm (fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hL.mapsTo_radialScaleFromBall hx) ?_
  intro y hy
  exact ⟨radialScaleToBall L y, hL.mapsTo_radialScaleToBall hy,
    hL.radialScaleFromBall_radialScaleToBall y⟩

/-- For `x ∈ closedBall (0 : E) 1`, `radialScaleFromBall L x ∈ frontier L` iff `‖x‖ = 1`. -/
theorem radialScaleFromBall_mem_frontier_iff (hL : IsStarBody L) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) :
    radialScaleFromBall L x ∈ frontier L ↔ ‖x‖ = 1 := by
  constructor
  · intro hfr
    have himg : hL.radialScaleHomeomorph '' frontier (closedBall (0 : E) 1) = frontier L := by
      rw [hL.radialScaleHomeomorph.image_frontier, hL.image_radialScaleHomeomorph_closedBall]
    rw [← himg] at hfr
    obtain ⟨z, hz, hzx⟩ := hfr
    have hzx_eq : z = x := hL.radialScaleHomeomorph.injective hzx
    subst hzx_eq
    have hx_not_int : z ∉ interior (closedBall (0 : E) 1) := by
      rw [isClosed_closedBall.frontier_eq] at hz
      exact hz.2
    have hx_not_ball : z ∉ ball (0 : E) 1 := fun h ↦
      hx_not_int (Metric.ball_subset_interior_closedBall h)
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx_not_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact le_antisymm hx hx_not_ball
  · intro hnorm
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    have hyL : radialScaleFromBall L x ∈ L := hL.mapsTo_radialScaleFromBall hx
    rw [hL.isClosed.frontier_eq]
    refine ⟨hyL, fun hyint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hyint
    have hunit : ‖x‖⁻¹ • x = x := by rw [hnorm, inv_one, one_smul]
    have hy_eq : radialScaleFromBall L x = radialFun L x • x := by
      rw [radialScaleFromBall_of_ne_zero L hx_ne, hunit]
    have hmem : (radialFun L x + δ / 2) • x ∈ L := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, hy_eq, add_smul, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (half_pos hδ).le, hnorm, mul_one]
      linarith
    have hr_pos : 0 < radialFun L x := hL.radialFun_pos hx_ne
    have hle := (smul_mem_iff_le_radialFun hL.isCompact hL.starConvex hL.zero_mem hx_ne
      (by linarith)).mp hmem
    linarith

/-- For `y ∈ L`, `radialScaleToBall L y ∈ sphere (0 : E) 1` iff `y ∈ frontier L`. -/
theorem radialScaleToBall_mem_sphere_iff (hL : IsStarBody L) {y : E} (hy : y ∈ L) :
    radialScaleToBall L y ∈ sphere (0 : E) 1 ↔ y ∈ frontier L := by
  have hx := hL.mapsTo_radialScaleToBall hy
  have hiff := hL.radialScaleFromBall_mem_frontier_iff hx
  rw [hL.radialScaleFromBall_radialScaleToBall] at hiff
  rw [mem_sphere_zero_iff_norm]
  exact hiff.symm

/-- **Boundary homeomorphism for star bodies**: the radial scaling maps restrict to an explicit
homeomorphism `Metric.sphere (0 : E) 1 ≃ₜ frontier L` for any star body `L`. -/
noncomputable def frontierHomeomorphUnitSphere (hL : IsStarBody L) :
    sphere (0 : E) 1 ≃ₜ frontier L where
  toFun u := ⟨radialScaleFromBall L u.1,
    (hL.radialScaleFromBall_mem_frontier_iff (sphere_subset_closedBall u.2)).mpr
      (mem_sphere_zero_iff_norm.mp u.2)⟩
  invFun y := ⟨radialScaleToBall L y.1,
    (hL.radialScaleToBall_mem_sphere_iff (hL.isClosed.frontier_subset y.2)).mpr y.2⟩
  left_inv u := Subtype.ext (hL.radialScaleToBall_radialScaleFromBall u.1)
  right_inv y := Subtype.ext (hL.radialScaleFromBall_radialScaleToBall y.1)
  continuous_toFun := (hL.continuous_radialScaleFromBall.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hL.continuous_radialScaleToBall.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_frontierHomeomorphUnitSphere_apply (hL : IsStarBody L) (u : sphere (0 : E) 1) :
    (hL.frontierHomeomorphUnitSphere u : E) = radialScaleFromBall L u.1 := rfl

@[simp, grind =]
theorem coe_frontierHomeomorphUnitSphere_symm_apply (hL : IsStarBody L) (y : frontier L) :
    (hL.frontierHomeomorphUnitSphere.symm y : E) = radialScaleToBall L y.1 := rfl

end IsStarBody

/-- Every compact convex set containing the origin in its interior is a star body (`IsStarBody`).
-/
theorem IsCompact.isStarBody_of_convex_zero_mem_interior {K : Set E}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) : IsStarBody K where
  isCompact := hKc
  starConvex := hKv.starConvex (interior_subset h0)
  zero_mem_interior := h0
  continuous_radialFun := by
    obtain ⟨r, hr, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hK_abs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
    have hball_abs : Absorbent ℝ (closedBall (0 : E) r) :=
      absorbent_nhds_zero (closedBall_mem_nhds 0 hr)
    have hgauge_le (w : E) : gauge K w ≤ r⁻¹ * ‖w‖ := by
      have h1 := gauge_mono hball_abs hr_sub w
      rw [gauge_closedBall hr.le] at h1
      rwa [div_eq_inv_mul] at h1
    have hgauge_cont : Continuous (gauge K) := by
      rw [Metric.continuous_iff]
      intro u ε hε
      refine ⟨ε / (r⁻¹ + 1), div_pos hε (by positivity), fun v hv ↦ ?_⟩
      have h1 : gauge K v ≤ gauge K u + gauge K (v - u) := by
        simpa using gauge_add_le hKv hK_abs u (v - u)
      have h2 : gauge K u ≤ gauge K v + gauge K (u - v) := by
        simpa using gauge_add_le hKv hK_abs v (u - v)
      have hdiff : |gauge K v - gauge K u| ≤ r⁻¹ * ‖v - u‖ := by
        rw [abs_sub_le_iff]
        refine ⟨(sub_le_iff_le_add'.mpr h1).trans (hgauge_le (v - u)),
          (sub_le_iff_le_add'.mpr h2).trans ?_⟩
        rw [← norm_sub_rev u v]
        exact hgauge_le (u - v)
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hv
      have hbound : r⁻¹ * ‖v - u‖ < ε := by
        have hle : r⁻¹ * ‖v - u‖ ≤ (r⁻¹ + 1) * ‖v - u‖ := by
          nlinarith [norm_nonneg (v - u)]
        have hlt : (r⁻¹ + 1) * ‖v - u‖ < ε := by
          rwa [lt_div_iff₀ (by positivity : 0 < r⁻¹ + 1), mul_comm] at hv
        exact lt_of_le_of_lt hle hlt
      exact lt_of_le_of_lt hdiff hbound
    have hradial_eq (u : sphere (0 : E) 1) : radialFun K u.1 = (gauge K u.1)⁻¹ := by
      have hu_ne : u.1 ≠ 0 := fun h0u ↦ by
        have := mem_sphere_zero_iff_norm.mp u.2
        simp [h0u] at this
      have hρ_pos : 0 < radialFun K u.1 := radialFun_pos_of_zero_mem_interior hKc h0 hu_ne
      have hmem : radialFun K u.1 • u.1 ∈ K :=
        radialFun_smul_mem hKc (interior_subset h0) hu_ne
      have hle : gauge K u.1 ≤ (radialFun K u.1)⁻¹ := by
        refine gauge_le_of_mem (inv_nonneg.mpr hρ_pos.le) ⟨radialFun K u.1 • u.1, hmem, ?_⟩
        dsimp; rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      have hge : (radialFun K u.1)⁻¹ ≤ gauge K u.1 := by
        rw [gauge_def']
        refine le_csInf ⟨(radialFun K u.1)⁻¹, inv_pos.mpr hρ_pos, ?_⟩ ?_
        · simpa [inv_inv] using hmem
        · rintro t ⟨ht_pos, htu⟩
          have ht_le := (smul_mem_iff_le_radialFun hKc (hKv.starConvex (interior_subset h0))
            (interior_subset h0) hu_ne (inv_nonneg.mpr ht_pos.le)).mp htu
          exact (inv_le_comm₀ ht_pos hρ_pos).mp ht_le
      have hgauge_eq : gauge K u.1 = (radialFun K u.1)⁻¹ := le_antisymm hle hge
      rw [hgauge_eq, inv_inv]
    have hfun : (fun u : sphere (0 : E) 1 ↦ radialFun K u.1) =
        fun u : sphere (0 : E) 1 ↦ (gauge K u.1)⁻¹ := funext hradial_eq
    rw [hfun]
    refine Continuous.inv₀ (hgauge_cont.comp continuous_subtype_val) fun u ↦ ?_
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hKc.isBounded
    have hR_pos : 0 < max R 1 := by positivity
    have hgauge_ge : (max R 1)⁻¹ ≤ gauge K u.1 := by
      have hsub : K ⊆ closedBall (0 : E) (max R 1) :=
        fun z hz ↦ Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hz)
      have hmono := gauge_mono hK_abs hsub u.1
      rw [gauge_closedBall hR_pos.le, mem_sphere_zero_iff_norm.mp u.2, one_div] at hmono
      exact hmono
    exact (lt_of_lt_of_le (inv_pos.mpr hR_pos) hgauge_ge).ne'

/-- Translating a polytope `Q` by `-p₀` for an interior point `p₀ ∈ interior Q` yields a star body.
-/
theorem IsPolytope.isStarBody_neg_vadd {Q : Set E} (hQ : IsPolytope Q) {p₀ : E}
    (hp₀ : p₀ ∈ interior Q) : IsStarBody ((-p₀) +ᵥ Q) :=
  IsCompact.isStarBody_of_convex_zero_mem_interior (hQ.isCompact.vadd (-p₀))
    (hQ.convex.vadd (-p₀)) <| by
      have h : (-p₀) +ᵥ p₀ ∈ (-p₀) +ᵥ interior Q := vadd_mem_vadd_set hp₀
      simpa [vadd_eq_add, interior_vadd] using h

omit [NormedSpace ℝ E] in
/-- Translating the frontier of `-p₀ +ᵥ Q` by `+p₀` preserves membership in `frontier Q`. -/
theorem addLeft_mem_frontier_vadd_neg {p₀ : E} {Q : Set E} {y : E}
    (hy : y ∈ frontier ((-p₀) +ᵥ Q)) : Homeomorph.addLeft p₀ y ∈ frontier Q := by
  have himg : Homeomorph.addLeft p₀ '' frontier ((-p₀) +ᵥ Q) = frontier Q := by
    rw [(Homeomorph.addLeft p₀).image_frontier]
    congr 1; ext x
    simp only [Homeomorph.coe_addLeft, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨a, ⟨z, hz, haz⟩, hax⟩ ↦ by simpa [← hax, ← haz] using hz,
      fun hx ↦ ⟨-p₀ + x, ⟨x, hx, rfl⟩, by abel⟩⟩
  exact himg ▸ mem_image_of_mem _ hy

omit [NormedSpace ℝ E] in
/-- Translating a boundary point of `Q` by `-p₀` lands in `frontier ((-p₀) +ᵥ Q)`. -/
theorem addLeft_symm_mem_frontier_vadd_neg {p₀ : E} {Q : Set E} {z : E}
    (hz : z ∈ frontier Q) : (Homeomorph.addLeft p₀).symm z ∈ frontier ((-p₀) +ᵥ Q) := by
  have himg : Homeomorph.addLeft p₀ '' frontier ((-p₀) +ᵥ Q) = frontier Q := by
    rw [(Homeomorph.addLeft p₀).image_frontier]
    congr 1; ext x
    simp only [Homeomorph.coe_addLeft, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨a, ⟨w, hw, haw⟩, hax⟩ ↦ by simpa [← hax, ← haw] using hw,
      fun hx ↦ ⟨-p₀ + x, ⟨x, hx, rfl⟩, by abel⟩⟩
  obtain ⟨y, hy, hyz⟩ := himg.symm ▸ hz
  rw [← hyz, (Homeomorph.addLeft p₀).symm_apply_apply]
  exact hy

/-- Explicit homeomorphism `Metric.sphere (0 : E) 1 ≃ₜ frontier Q` for any compact convex polytope
`Q` together with an interior point `p₀ ∈ interior Q`. -/
noncomputable def IsPolytope.frontierHomeomorphUnitSphereOfMemInterior {Q : Set E}
    (hQ : IsPolytope Q) {p₀ : E} (hp₀ : p₀ ∈ interior Q) :
    sphere (0 : E) 1 ≃ₜ frontier Q :=
  (IsPolytope.isStarBody_neg_vadd hQ hp₀).frontierHomeomorphUnitSphere.trans
    { toFun := fun y ↦ ⟨Homeomorph.addLeft p₀ y.1, addLeft_mem_frontier_vadd_neg y.2⟩
      invFun := fun z ↦ ⟨(Homeomorph.addLeft p₀).symm z.1,
        addLeft_symm_mem_frontier_vadd_neg z.2⟩
      left_inv := fun y ↦ Subtype.ext ((Homeomorph.addLeft p₀).symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext ((Homeomorph.addLeft p₀).apply_symm_apply z.1)
      continuous_toFun :=
        Continuous.subtype_mk ((Homeomorph.addLeft p₀).continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk
          ((Homeomorph.addLeft p₀).symm.continuous.comp continuous_subtype_val) _ }

/-- Every convex polytope `Q` with nonempty interior has frontier homeomorphic to the unit sphere
`Metric.sphere (0 : E) 1`. -/
theorem IsPolytope.nonempty_frontierHomeomorphUnitSphere {Q : Set E} (hQ : IsPolytope Q)
    (hQint : (interior Q).Nonempty) : Nonempty (sphere (0 : E) 1 ≃ₜ frontier Q) :=
  let ⟨_, hp₀⟩ := hQint
  ⟨IsPolytope.frontierHomeomorphUnitSphereOfMemInterior hQ hp₀⟩

end StarBodyFrontier

/-! ### 3. Concrete positive and negative witnesses -/

section Witnesses

private lemma stdEuclideanSimplex_two_frontier :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    frontier Q =
      convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _) ∪
        convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₁} : Set _) ∪
        convexHull ℝ ({e₀, e₁} : Set _) := by
  intro e₀ e₁ Q
  have hcl : IsClosed Q := TauCeti.isClosed_fullSimplex 2
  rw [hcl.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, mem_union, convexHull_pair]
  constructor
  · rintro ⟨hxQ, hxint⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hxQ
    rw [TauCeti.mem_interior_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hxint
    obtain ⟨⟨hx0, hx1⟩, hxsum⟩ := hxQ
    have hcase : x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1 := by
      by_contra h
      push Not at h
      exact hxint ⟨⟨hx0.lt_of_ne' h.1, hx1.lt_of_ne' h.2.1⟩, hxsum.lt_of_ne h.2.2⟩
    rcases hcase with h0 | h1 | hs
    · left; right
      refine ⟨1 - x 1, x 1, by linarith, hx1, by ring, ?_⟩
      ext i; fin_cases i <;> simp [e₁, h0]
    · left; left
      refine ⟨1 - x 0, x 0, by linarith, hx0, by ring, ?_⟩
      ext i; fin_cases i <;> simp [e₀, h1]
    · right
      refine ⟨x 0, x 1, hx0, hx1, hs, ?_⟩
      ext i; fin_cases i <;> simp [e₀, e₁]
  · rintro ((⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩) | ⟨a, b, ha, hb, hab, rfl⟩)
    · refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [e₀]; linarith,
        by simp [e₀]; linarith⟩, fun hint ↦ ?_⟩
      have h1 := (TauCeti.mem_interior_fullSimplex_iff.mp hint).1 1
      simp [e₀] at h1
    · refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [e₁]; linarith,
        by simp [e₁]; linarith⟩, fun hint ↦ ?_⟩
      have h0 := (TauCeti.mem_interior_fullSimplex_iff.mp hint).1 0
      simp [e₁] at h0
    · refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [e₀, e₁] <;>
        linarith, by simp [Fin.sum_univ_two, e₀, e₁]; linarith⟩, fun hint ↦ ?_⟩
      have hs := (TauCeti.mem_interior_fullSimplex_iff.mp hint).2
      simp [Fin.sum_univ_two, e₀, e₁] at hs
      linarith

/-- Positive witness on `TauCeti.fullSimplex 2`: the three edges `{0, e₀}`, `{0, e₁}`, `{e₀, e₁}`
form an explicit boundary simplicial triangulation of `frontier (TauCeti.fullSimplex 2)`. -/
theorem exists_boundary_triangulation_fullSimplex_two :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    ∃ ℬ : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
      ℬ.card = 3 ∧
      (∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → EuclideanSpace ℝ (Fin 2)) ∧
        (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Q.extremePoints ℝ ∧ V.card = 2) ∧
      (⋃ V ∈ ℬ, convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) = frontier Q ∧
      (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
        convexHull ℝ (V₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          convexHull ℝ (V₂ : Set (EuclideanSpace ℝ (Fin 2))) =
          convexHull ℝ ((V₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
            (V₂ : Set (EuclideanSpace ℝ (Fin 2))))) := by
  classical
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Q : Set E2 := TauCeti.fullSimplex 2
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let E₀ : Finset E2 := {0, e₀}
  let E₁ : Finset E2 := {0, e₁}
  let E₂ : Finset E2 := {e₀, e₁}
  have h0e₀ : (0 : E2) ≠ e₀ := fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 0) h; simp [e₀] at this
  have h0e₁ : (0 : E2) ≠ e₁ := fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 1) h; simp [e₁] at this
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 0) h; simp [e₀, e₁] at this
  have hE₀₁ : E₀ ≠ E₁ := fun h ↦ h0e₁.symm <| by
    have : e₁ ∈ E₀ := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim id fun heq ↦ False.elim (he₀₁ heq.symm)
  have hE₀₂ : E₀ ≠ E₂ := fun h ↦ by
    have : (0 : E2) ∈ E₂ := h ▸ Finset.mem_insert_self _ _
    simp only [E₂, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim h0e₀ h0e₁
  have hE₁₂ : E₁ ≠ E₂ := fun h ↦ by
    have : (0 : E2) ∈ E₂ := h ▸ Finset.mem_insert_self _ _
    simp only [E₂, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim h0e₀ h0e₁
  have hQ_ext : Q.extremePoints ℝ = {0, e₀, e₁} := by
    have hs := (Affine.Simplex.stdEuclideanSimplex_closedSimplex 2).symm
    change Q = (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex at hs
    rw [hs, extremePoints_closedSimplex]
    ext x; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (Affine.Simplex.stdEuclideanSimplex_points_zero 2)
      · exact Or.inr (Or.inl ((Affine.Simplex.stdEuclideanSimplex_points_succ (k := 2) 0).trans
          (by simp [e₀])))
      · exact Or.inr (Or.inr ((Affine.Simplex.stdEuclideanSimplex_points_succ (k := 2) 1).trans
          (by simp [e₁])))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Affine.Simplex.stdEuclideanSimplex_points_zero 2⟩
      · exact ⟨(0 : Fin 2).succ,
          (Affine.Simplex.stdEuclideanSimplex_points_succ (k := 2) 0).trans (by simp [e₀])⟩
      · exact ⟨(1 : Fin 2).succ,
          (Affine.Simplex.stdEuclideanSimplex_points_succ (k := 2) 1).trans (by simp [e₁])⟩
  have hind_pair {p q : E2} (hpq : p ≠ q) :
      AffineIndependent ℝ (Subtype.val : ({p, q} : Finset _) → E2) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    let S : Finset E2 := {p, q}
    let ip : S := ⟨p, by simp [S]⟩; let iq : S := ⟨q, by simp [S]⟩
    have huniv : (Finset.univ : Finset S) = {ip, iq} := by
      ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, ip, iq, true_iff]; simpa [S] using hz
    have hpq' : ip ≠ iq := fun h ↦ hpq (congrArg Subtype.val h)
    rw [Finset.univ.weightedVSub_eq_linear_combination hw, huniv, Finset.sum_pair hpq'] at hsum
    rw [huniv, Finset.sum_pair hpq'] at hw
    have hw_eq : w iq • (q - p) = 0 := by
      have hwp : w ip = -w iq := by linarith
      dsimp [ip, iq] at hsum
      rw [← hsum, hwp]; module
    have hq0 : w iq = 0 := (smul_eq_zero.mp hw_eq).resolve_right (sub_ne_zero.mpr hpq.symm)
    have hp0 : w ip = 0 := by linarith
    have hi : i ∈ ({ip, iq} : Finset S) := huniv ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  let ℬ : Finset (Finset E2) := {E₀, E₁, E₂}
  refine ⟨ℬ, ?_, fun V hV ↦ ?_, ?_, fun V₁ h₁ V₂ h₂ ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hE₀₁, hE₀₂]), Finset.card_pair hE₁₂]
  · simp only [ℬ, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl | rfl
    · refine ⟨Finset.insert_nonempty _ _, hind_pair h0e₀, ?_, Finset.card_pair h0e₀⟩
      rw [hQ_ext]; intro z hz; simp only [E₀, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> simp
    · refine ⟨Finset.insert_nonempty _ _, hind_pair h0e₁, ?_, Finset.card_pair h0e₁⟩
      rw [hQ_ext]; intro z hz; simp only [E₁, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> simp
    · refine ⟨Finset.insert_nonempty _ _, hind_pair he₀₁, ?_, Finset.card_pair he₀₁⟩
      rw [hQ_ext]; intro z hz; simp only [E₂, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> simp
  · rw [stdEuclideanSimplex_two_frontier]
    simp only [ℬ, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    have hE₀ : (E₀ : Set E2) = {(0 : E2), e₀} := by simp [E₀]
    have hE₁ : (E₁ : Set E2) = {(0 : E2), e₁} := by simp [E₁]
    have hE₂ : (E₂ : Set E2) = {e₀, e₁} := by simp [E₂]
    rw [hE₀, hE₁, hE₂, union_assoc]
  · have hE₀ : (E₀ : Set E2) = {(0 : E2), e₀} := by simp [E₀]
    have hE₁ : (E₁ : Set E2) = {(0 : E2), e₁} := by simp [E₁]
    have hE₂ : (E₂ : Set E2) = {e₀, e₁} := by simp [E₂]
    have h01 : convexHull ℝ (E₀ : Set E2) ∩ convexHull ℝ (E₁ : Set E2) =
        convexHull ℝ ((E₀ : Set E2) ∩ (E₁ : Set E2)) := by
      refine Subset.antisymm ?_ (subset_inter
        (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
      rintro x ⟨hx₀, hx₁⟩
      rw [hE₀, convexHull_pair] at hx₀; rw [hE₁, convexHull_pair] at hx₁
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx₀; obtain ⟨u, v, hu, hv, huv, hmix⟩ := hx₁
      have ht0 : t = 0 := by
        have h0c := congrArg (fun z : E2 ↦ z 0) hmix
        dsimp [E2] at h0c
        simpa [e₀, e₁] using h0c.symm
      rw [ht0, show s = 1 by linarith, one_smul, zero_smul, add_zero]
      exact subset_convexHull ℝ _ ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    have h02 : convexHull ℝ (E₀ : Set E2) ∩ convexHull ℝ (E₂ : Set E2) =
        convexHull ℝ ((E₀ : Set E2) ∩ (E₂ : Set E2)) := by
      refine Subset.antisymm ?_ (subset_inter
        (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
      rintro x ⟨hx₀, hx₂⟩
      rw [hE₀, convexHull_pair] at hx₀; rw [hE₂, convexHull_pair] at hx₂
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx₀; obtain ⟨u, v, hu, hv, huv, hmix⟩ := hx₂
      have hv0 : v = 0 := by
        have h1c := congrArg (fun z : E2 ↦ z 1) hmix
        dsimp [E2] at h1c
        simpa [e₀, e₁] using h1c
      rw [← hmix, hv0, show u = 1 by linarith, one_smul, zero_smul, add_zero]
      exact subset_convexHull ℝ _
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
    have h12 : convexHull ℝ (E₁ : Set E2) ∩ convexHull ℝ (E₂ : Set E2) =
        convexHull ℝ ((E₁ : Set E2) ∩ (E₂ : Set E2)) := by
      refine Subset.antisymm ?_ (subset_inter
        (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
      rintro x ⟨hx₁, hx₂⟩
      rw [hE₁, convexHull_pair] at hx₁; rw [hE₂, convexHull_pair] at hx₂
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx₁; obtain ⟨u, v, hu, hv, huv, hmix⟩ := hx₂
      have hu0 : u = 0 := by
        have h0c := congrArg (fun z : E2 ↦ z 0) hmix
        dsimp [E2] at h0c
        simpa [e₀, e₁] using h0c
      rw [← hmix, hu0, show v = 1 by linarith, zero_smul, one_smul, zero_add]
      exact subset_convexHull ℝ _
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
         Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    simp only [ℬ, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · simp
    · exact h01
    · exact h02
    · rw [inter_comm (convexHull ℝ (E₁ : Set E2)), inter_comm (E₁ : Set E2)]; exact h01
    · simp
    · exact h12
    · rw [inter_comm (convexHull ℝ (E₂ : Set E2)), inter_comm (E₂ : Set E2)]; exact h02
    · rw [inter_comm (convexHull ℝ (E₂ : Set E2)), inter_comm (E₂ : Set E2)]; exact h12
    · simp

/-- Positive witness in `EuclideanSpace ℝ (Fin 3)`: `TauCeti.fullSimplex 3` admits a boundary
triangulation into `2`-simplices (triangles of cardinality `3`) covering
`frontier (TauCeti.fullSimplex 3)`. -/
theorem exists_boundary_triangulation_fullSimplex_three :
    ∃ ℬ : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      ℬ.Nonempty ∧
      (∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → EuclideanSpace ℝ (Fin 3)) ∧
        (V : Set _) ⊆ (TauCeti.fullSimplex 3).extremePoints ℝ ∧ V.card = 3) ∧
      (⋃ V ∈ ℬ, convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) =
        frontier (TauCeti.fullSimplex 3) ∧
      (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
        convexHull ℝ (V₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (V₂ : Set (EuclideanSpace ℝ (Fin 3))) =
          convexHull ℝ ((V₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
            (V₂ : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      (TauCeti.fullSimplex 3).extremePoints ℝ ⊆ ⋃ V ∈ ℬ, (V : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hS : IsSimplex (TauCeti.fullSimplex 3) := by simpa using isSimplex_stdEuclideanSimplex 3
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨ℬ, hprop, hcov, hinter, _, hext⟩ :=
    exists_boundary_simplicialTriangulation_of_isPolytope hdim (IsSimplex.isPolytope hS)
      hS.nonempty_interior
  have hℬne : ℬ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hcov
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty] at hcov
    have h0fr : (0 : EuclideanSpace ℝ (Fin 3)) ∈ frontier (TauCeti.fullSimplex 3) := by
      rw [(TauCeti.isClosed_fullSimplex 3).frontier_eq]
      refine ⟨TauCeti.zero_mem_fullSimplex 3, fun h0int ↦ ?_⟩
      have h0 := (TauCeti.mem_interior_fullSimplex_iff.mp h0int).1 0
      simp at h0
    rw [← hcov] at h0fr
    exact h0fr
  refine ⟨ℬ, hℬne, fun V hV ↦ ?_, hcov, hinter, hext⟩
  have hv := hprop V hV
  rw [finrank_euclideanSpace_fin] at hv
  exact hv

/-- Star-body radial homeomorphism witness: a centered translate of `TauCeti.fullSimplex 2` is an
`IsStarBody` whose frontier is radially homeomorphic to
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem nonempty_sphere_homeomorph_frontier_fullSimplex_two :
    let c : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1 / 4, 1 / 4]
    let L : Set (EuclideanSpace ℝ (Fin 2)) := (-c) +ᵥ TauCeti.fullSimplex 2
    IsStarBody L ∧ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ frontier L) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let L : Set (EuclideanSpace ℝ (Fin 2)) := (-c) +ᵥ TauCeti.fullSimplex 2
  have hc_int : c ∈ interior (TauCeti.fullSimplex 2) := by
    rw [TauCeti.mem_interior_fullSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [c], ?_⟩
    simp [c, Fin.sum_univ_two]; norm_num
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior L := by
    have h := vadd_mem_vadd_set (a := -c) hc_int
    simpa [L, vadd_eq_add, interior_vadd] using h
  have hL : IsStarBody L :=
    IsCompact.isStarBody_of_convex_zero_mem_interior ((TauCeti.isCompact_fullSimplex 2).vadd (-c))
      ((TauCeti.convex_fullSimplex 2).vadd (-c)) h0_int
  exact ⟨hL, ⟨hL.frontierHomeomorphUnitSphere⟩⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: two nondegenerate triangles
`{(0,0), (2,0), (0,2)}` and `{(1/2, 1/2), (2,2), (0,2)}` meet at `(1/2, 1/2)` in the intrinsic
interior of the first triangle, violating both the simplicial intersection property and the
intrinsic-frontier intersection property. -/
theorem exists_not_boundary_triangulation_euclidean_two :
    ∃ (T₁ T₂ : Finset (EuclideanSpace ℝ (Fin 2))),
      T₁.card = 3 ∧ T₂.card = 3 ∧
      AffineIndependent ℝ (Subtype.val : T₁ → EuclideanSpace ℝ (Fin 2)) ∧
      AffineIndependent ℝ (Subtype.val : T₂ → EuclideanSpace ℝ (Fin 2)) ∧
      convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 2))) ≠
        convexHull ℝ ((T₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (T₂ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
            convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          intrinsicFrontier ℝ (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2)))) ∩
            intrinsicFrontier ℝ (convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 2))))) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let T₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let T₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁, p₂}
  have hind3 {a b c : EuclideanSpace ℝ (Fin 2)}
      (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
      AffineIndependent ℝ (Subtype.val : ({a, b, c} : Finset _) → EuclideanSpace ℝ (Fin 2)) ∧
        ({a, b, c} : Finset _).card = 3 := by
    have hab : a ≠ b := fun h ↦ hdet (by subst h; simp)
    have hac : a ≠ c := fun h ↦ hdet (by subst h; simp)
    have hbc : b ≠ c := fun h ↦ hdet (by subst h; ring)
    refine ⟨?_, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
    let ia : S := ⟨a, by simp [S]⟩; let ib : S := ⟨b, by simp [S]⟩; let ic : S := ⟨c, by simp [S]⟩
    have huniv : (Finset.univ : Finset S) = {ia, ib, ic} := by
      ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, ia, ib, ic, true_iff]; simpa [S] using hz
    have hab' : ia ≠ ib := fun h ↦ hab (congrArg Subtype.val h)
    have hac' : ia ≠ ic := fun h ↦ hac (congrArg Subtype.val h)
    have hbc' : ib ≠ ic := fun h ↦ hbc (congrArg Subtype.val h)
    rw [Finset.univ.weightedVSub_eq_linear_combination hw, huniv,
      Finset.sum_insert (by simp [hab', hac']), Finset.sum_pair hbc'] at hsum
    rw [huniv, Finset.sum_insert (by simp [hab', hac']), Finset.sum_pair hbc'] at hw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, ia, ib, ic] at h0 h1
    have hb0 : w ib = 0 := (mul_eq_zero.mp (by linear_combination (c 1 - a 1) * h0 -
      (c 0 - a 0) * h1 - ((c 1 - a 1) * a 0 - (c 0 - a 0) * a 1) * hw)).resolve_right hdet
    have hc0 : w ic = 0 := (mul_eq_zero.mp (by linear_combination -(b 1 - a 1) * h0 +
      (b 0 - a 0) * h1 + ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1) * hw)).resolve_right hdet
    have ha0 : w ia = 0 := by linarith
    have hi : i ∈ ({ia, ib, ic} : Finset S) := huniv ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  obtain ⟨hT₁_ind, hT₁_card⟩ := hind3 (a := p₀) (b := p₁) (c := p₂) (by simp [p₀, p₁, p₂])
  obtain ⟨hT₂_ind, hT₂_card⟩ := hind3 (a := q₀) (b := q₁) (c := p₂) (by simp [q₀, q₁, p₂]; norm_num)
  have hq₀_T₁_int : q₀ ∈ intrinsicInterior ℝ (convexHull ℝ (T₁ : Set _)) := by
    rw [mem_intrinsicInterior_convexHull_finset_iff hT₁_ind]
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [p₀, p₁] at this
    have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [p₀, p₂] at this
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [p₁, p₂] at this
    let w : T₁ → ℝ := fun v ↦ if v.1 = p₀ then 1 / 2 else if v.1 = p₁ then 1 / 4 else 1 / 4
    have hsum1 : ∑ v : T₁, w v = 1 := by
      rw [Finset.sum_coe_sort T₁
        (fun x ↦ if x = p₀ then 1 / 2 else if x = p₁ then 1 / 4 else 1 / 4)]
      simp [T₁, Finset.sum_insert, hp₀₁, hp₀₂, hp₁₂, hp₀₁.symm, hp₀₂.symm]
      norm_num
    have hsum2 : ∑ v : T₁, w v • (v : EuclideanSpace ℝ (Fin 2)) = q₀ := by
      change ∑ v : T₁, (if v.1 = p₀ then (1 / 2 : ℝ) else if v.1 = p₁ then 1 / 4 else 1 / 4) •
        (v : EuclideanSpace ℝ (Fin 2)) = q₀
      rw [Finset.sum_coe_sort T₁ (fun x ↦
        (if x = p₀ then (1 / 2 : ℝ) else if x = p₁ then 1 / 4 else 1 / 4) • x)]
      simp only [T₁, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, hp₀₁, hp₀₂, hp₁₂, or_self, not_false_eq_true, ↓reduceIte,
        hp₀₁.symm, hp₀₂.symm, hp₁₂.symm]
      ext i; fin_cases i <;> simp [p₀, p₁, p₂, q₀] <;> norm_num
    exact ⟨w, fun v ↦ by dsimp [w]; split_ifs <;> norm_num, hsum1, hsum2⟩
  have hq₀_inter : q₀ ∈ convexHull ℝ (T₁ : Set _) ∩ convexHull ℝ (T₂ : Set _) :=
    ⟨intrinsicInterior_subset hq₀_T₁_int, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
  have hT₁₂_sub : (T₁ : Set _) ∩ (T₂ : Set _) ⊆ {p₂} := by
    intro z ⟨hz₁, hz₂⟩
    simp only [T₁, T₂, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz₁ hz₂ ⊢
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
    exacts [False.elim (by have := congrArg (· 0) h; simp [p₀, q₀] at this),
      False.elim (by have := congrArg (· 0) h; simp [p₀, q₁] at this), h,
      False.elim (by have := congrArg (· 0) h; simp [p₁, q₀] at this; norm_num at this),
      False.elim (by have := congrArg (· 1) h; simp [p₁, q₁] at this), h, rfl, rfl, rfl]
  refine ⟨T₁, T₂, hT₁_card, hT₂_card, hT₁_ind, hT₂_ind, fun heq ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem : q₀ ∈ convexHull ℝ ({p₂} : Set _) := convexHull_mono hT₁₂_sub (heq ▸ hq₀_inter)
    rw [convexHull_singleton, mem_singleton_iff] at hmem
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    simp [q₀, p₂] at this
  · have hmem := (hsub hq₀_inter).1
    rw [← (T₁.finite_toSet.isClosed_convexHull ℝ).sdiff_intrinsicInterior] at hmem
    exact hmem.2 hq₀_T₁_int

end Witnesses

end Convex
