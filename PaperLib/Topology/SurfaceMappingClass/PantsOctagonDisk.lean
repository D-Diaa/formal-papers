/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.PantsCollarShift
public import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Disk

/-!
# Fundamental Octagon Disk, Filled Hull, and Frontier for Pairs of Pants

This module develops the closed-disk geometry and boundary decomposition of the fundamental
hyperbolic octagon `P.pantsOctagon p = P.tileCarrier p false ∪ P.tileCarrier p true`:

1. **Topological filled-hull identity** (`eq_filledHull_frontier_of_homeomorph_closedBall`):
   any compact subset `K ⊆ ℂ` homeomorphic to `closedBall (0 : ℂ) 1` with `sphere (0 : ℂ) 1`
   corresponding to `frontier K` satisfies `K = TauCeti.filledHull (frontier K)`.
2. **Hexagon side and half-plane helpers**:
   - `hex_side_subset`: all six sides of `P.hex p` lie on the cuff axes and orthogeodesic seams.
   - `hex_vertex_mem_leftHalfPlane`: non-incident vertices of `P.hex p` lie strictly inside
     `leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic i)`.
   - `leftHalfPlane_sideGeodesic_cuffSide`: cuff-side half-planes of `P.hex p` equal
     `leftHalfPlane (P.axis p s)`.
3. **Eight-half-plane representation, closed-disk homeomorphism, and frontier**:
   - `pantsOctagon_eq_iInter_eight`: `P.pantsOctagon p` is the intersection of eight closed
     hyperbolic half-planes.
   - `exists_homeomorph_closedBall_pantsOctagon`: `closedBall (0 : ℂ) 1 ≃ₜ P.pantsOctagon p`
     matching `sphere (0 : ℂ) 1` with `frontier (P.pantsOctagon p)`.
   - `frontier_pantsOctagon_subset`: `frontier (P.pantsOctagon p)` lies inside
     `(interior (P.pantsCover p))ᶜ ∪ G • P.seamSegment p 1 ∪ G • P.seamSegment p 2`.
-/

public section

noncomputable section

open scoped Real MatrixGroups Topology Pointwise
open Set Metric Topology UpperHalfPlane Filter TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation rotation)

namespace TauCeti.UpperHalfPlane

/-! ### 1. General Filled-Hull Identity for Compact Closed Topological Disks in `ℂ` -/

/-- Any compact subset `K ⊆ ℂ` admitting a homeomorphism `e : closedBall 0 1 ≃ₜ K` sending
`sphere 0 1` onto `frontier K` equals `TauCeti.filledHull (frontier K)`. -/
theorem eq_filledHull_frontier_of_homeomorph_closedBall {K : Set ℂ} (hK_cpt : IsCompact K)
    (e : closedBall (0 : ℂ) 1 ≃ₜ K)
    (he_fr : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (e u : ℂ) ∈ frontier K) :
    K = TauCeti.filledHull (frontier K) := by
  have hK_cl : IsClosed K := hK_cpt.isClosed
  have hfr_sub : frontier K ⊆ K := by
    rw [frontier, hK_cl.closure_eq]; exact Set.sdiff_subset
  have hK_sub : K ⊆ TauCeti.filledHull (frontier K) :=
    TauCeti.subset_filledHull_of_frontier_subset hK_cpt.isBounded subset_rfl
  let ψ : sphere (0 : ℂ) 1 ≃ₜ frontier K :=
    { toFun := fun u ↦ ⟨(e ⟨u.1, sphere_subset_closedBall u.2⟩ : ℂ),
        (he_fr ⟨u.1, sphere_subset_closedBall u.2⟩).1 u.2⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, hfr_sub y.2⟩ : ℂ),
        (he_fr (e.symm ⟨y.1, hfr_sub y.2⟩)).2 (by
          simpa only [Homeomorph.apply_symm_apply] using y.2)⟩
      left_inv := fun u ↦ Subtype.ext (by
        have h := e.symm_apply_apply ⟨u.1, sphere_subset_closedBall u.2⟩
        exact congrArg (fun a : closedBall (0 : ℂ) 1 ↦ (a : ℂ)) h)
      right_inv := fun y ↦ Subtype.ext (by
        have h := e.apply_symm_apply ⟨y.1, hfr_sub y.2⟩
        exact congrArg (fun a : K ↦ (a : ℂ)) h)
      continuous_toFun :=
        (continuous_subtype_val.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have hJ : TauCeti.IsJordanCurve (frontier K) :=
    TauCeti.isJordanCurve_iff.mpr ⟨ψ.symm.trans (TauCeti.sphereCircleHomeomorph 0 one_pos)⟩
  obtain ⟨E, -, -, hEB, -⟩ :=
    TauCeti.exists_homeomorph_complex_filledHull_of_boundary hJ ψ
  have hconn : IsConnected (TauCeti.filledHull (frontier K) \ frontier K) := by
    rw [← hEB]
    exact (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos) |>.image E
      E.continuous.continuousOn
  have hU_sub : interior K ⊆ TauCeti.filledHull (frontier K) \ frontier K := fun z hz ↦
    ⟨hK_sub (interior_subset hz), fun hfr ↦ hfr.2 hz⟩
  have hU_ne : (interior K).Nonempty := by
    let u0 : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    refine ⟨(e u0 : ℂ), ?_⟩
    have hnot : (e u0 : ℂ) ∉ frontier K := by
      rw [← he_fr u0, mem_sphere_zero_iff_norm]; simp [u0]
    have hmem : (e u0 : ℂ) ∈ K := (e u0).2
    rw [frontier, hK_cl.closure_eq] at hnot
    exact not_not.mp fun hi ↦ hnot ⟨hmem, hi⟩
  have hcov : TauCeti.filledHull (frontier K) \ frontier K ⊆ interior K ∪ Kᶜ := fun z hz ↦ by
    by_cases hK : z ∈ K
    · left
      by_contra hni
      exact hz.2 (by rw [frontier, hK_cl.closure_eq]; exact ⟨hK, hni⟩)
    · exact Or.inr hK
  have hsub_K : TauCeti.filledHull (frontier K) \ frontier K ⊆ K := by
    intro z hz
    by_contra hnotK
    obtain ⟨w, _, hwI, hwC⟩ := hconn.isPreconnected (interior K) Kᶜ isOpen_interior
      hK_cl.isOpen_compl hcov
      (hU_ne.mono fun x hx ↦ ⟨hU_sub hx, hx⟩) ⟨z, hz, hnotK⟩
    exact hwC (interior_subset hwI)
  refine Set.Subset.antisymm hK_sub fun z hz ↦ ?_
  by_cases hfr : z ∈ frontier K
  · exact hfr_sub hfr
  · exact hsub_K ⟨hz, hfr⟩

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### 2. Hexagon Side and Half-Plane Helpers -/

/-- The six sides of `P.hex p` lie alternately on the three cuff axes `P.axis p s` and the three
common perpendicular seams. -/
theorem hex_side_subset (P : PantsDecomposition Γ ι) (p : ι) :
    (P.hex p).side 0 ⊆ Set.range (geodesicLine (P.axis p 0)) ∧
    (P.hex p).side 1 ⊆ Set.range (geodesicLine (P.seam p)) ∧
    (P.hex p).side 2 ⊆ Set.range (geodesicLine (P.axis p 1)) ∧
    (P.hex p).side 3 ⊆
      Set.range (geodesicLine (commonPerpendicular (P.isCCW p).areUltraparallel_12)) ∧
    (P.hex p).side 4 ⊆ Set.range (geodesicLine (P.axis p 2)) ∧
    (P.hex p).side 5 ⊆
      Set.range (geodesicLine (commonPerpendicular (P.isCCW p).areUltraparallel_20)) := by
  rcases rightAngledHexagon_side_subset (P.isCCW p) with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [P.hex_def, P.seam_def, P.axis_def, P.axis_def, P.axis_def]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Every vertex `i` of `P.hex p` belongs to side `i`. -/
theorem hex_vertex_mem_side_left (P : PantsDecomposition Γ ι) (p : ι) (i : Fin 6) :
    (P.hex p).vertex i ∈ (P.hex p).side i := by
  rw [CompactConvexPolygon.side_def]; exact left_mem_geodesicSegment _ _

/-- Every vertex `i + 1` of `P.hex p` belongs to side `i`. -/
theorem hex_vertex_mem_side_right (P : PantsDecomposition Γ ι) (p : ι) (i : Fin 6) :
    (P.hex p).vertex (i + 1) ∈ (P.hex p).side i := by
  rw [CompactConvexPolygon.side_def]; exact right_mem_geodesicSegment _ _

/-- Any vertex `j ∉ {i, i + 1}` of `P.hex p` lies strictly inside `leftHalfPlane` of side `i`. -/
theorem hex_vertex_mem_leftHalfPlane (P : PantsDecomposition Γ ι) (p : ι) {i j : Fin 6}
    (hji : j ≠ i) (hji' : j ≠ i + 1) :
    (P.hex p).vertex j ∈ leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic i) := by
  have h := (P.hex p).toConvexPolygon.vertex_mem_extLeftHalfPlane_sideGeodesic hji hji'
  rw [CompactConvexPolygon.vertex_toConvexPolygon, inl_mem_extLeftHalfPlane_iff] at h
  exact h

/-- Non-adjacent sides of `P.hex p` are disjoint. -/
theorem hex_disjoint_side_of_nonadjacent (P : PantsDecomposition Γ ι) (p : ι) {i j : Fin 6}
    (hji : j ≠ i) (hji1 : j ≠ i + 1) (hij1 : i ≠ j + 1) :
    Disjoint ((P.hex p).side i) ((P.hex p).side j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hzj_rg : z ∈ Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic j)) :=
    (P.hex p).toConvexPolygon.side_subset_range_sideGeodesic j
      (by simpa [CompactConvexPolygon.side_toConvexPolygon] using hzj)
  have hzL : z ∈ leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic j) := by
    by_cases h1 : z = (P.hex p).vertex i
    · rw [h1]; exact P.hex_vertex_mem_leftHalfPlane p hji.symm hij1
    · by_cases h2 : z = (P.hex p).vertex (i + 1)
      · rw [h2]
        have hne1 : i + 1 ≠ j := hji1.symm
        have hne2 : i + 1 ≠ j + 1 := fun h ↦ hji (add_right_cancel h).symm
        exact P.hex_vertex_mem_leftHalfPlane p hne1 hne2
      · refine (P.hex p).toConvexPolygon.mem_leftHalfPlane_of_mem_side
          (by simpa [CompactConvexPolygon.side_toConvexPolygon] using hzi) ?_ ?_ hji
        · rw [CompactConvexPolygon.vertex_toConvexPolygon]
          exact fun h ↦ h1 (Sum.inl.inj h).symm
        · rw [CompactConvexPolygon.vertex_toConvexPolygon]
          exact fun h ↦ h2 (Sum.inl.inj h).symm
  exact Set.disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine _) hzL hzj_rg

/-- Two geodesics with the same range whose left half-planes intersect have equal left
half-planes. -/
private lemma leftHalfPlane_eq_of_range_eq_and_inter {g h : PSL(2, ℝ)}
    (hr : Set.range (geodesicLine g) = Set.range (geodesicLine h))
    {w : ℍ} (hg : w ∈ leftHalfPlane g) (hh : w ∈ leftHalfPlane h) :
    leftHalfPlane g = leftHalfPlane h := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hr with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [leftHalfPlane_mul_dilation]
  · rw [leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hh
    exact (Set.disjoint_left.1 (disjoint_rightHalfPlane_leftHalfPlane g) hh hg).elim

/-- The cuff sides of `P.hex p` have the same left half-planes as `P.axis p s`. -/
theorem leftHalfPlane_sideGeodesic_cuffSide (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3) :
    leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic (cuffSide s)) =
      leftHalfPlane (P.axis p s) := by
  have hs := P.hex_side_subset p
  have hsub : (P.hex p).side (cuffSide s) ⊆ Set.range (geodesicLine (P.axis p s)) := by
    fin_cases s
    · simpa [cuffSide_def] using hs.1
    · simpa [cuffSide_def] using hs.2.2.1
    · simpa [cuffSide_def] using hs.2.2.2.2.1
  have hrange : Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic (cuffSide s))) =
      Set.range (geodesicLine (P.axis p s)) := by
    have h1 := P.hex_vertex_mem_side_left p (cuffSide s)
    have h2 := P.hex_vertex_mem_side_right p (cuffSide s)
    have hne := (P.hex p).vertex_ne_vertex_add_one (cuffSide s)
    have hs1 : (P.hex p).vertex (cuffSide s) ∈
        Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic (cuffSide s))) :=
      (P.hex p).toConvexPolygon.side_subset_range_sideGeodesic _
        (by simpa [CompactConvexPolygon.side_toConvexPolygon] using h1)
    have hs2 : (P.hex p).vertex (cuffSide s + 1) ∈
        Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic (cuffSide s))) :=
      (P.hex p).toConvexPolygon.side_subset_range_sideGeodesic _
        (by simpa [CompactConvexPolygon.side_toConvexPolygon] using h2)
    exact range_geodesicLine_eq_of_mem hne hs1 hs2 (hsub h1) (hsub h2)
  obtain ⟨w, hw⟩ := (P.hex p).toConvexPolygon.nonempty_interior_carrier
  have hwL : w ∈ leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic (cuffSide s)) := by
    rw [ConvexPolygon.interior_carrier] at hw
    exact Set.mem_iInter.1 hw (cuffSide s)
  have hwC : w ∈ (P.hex p).carrier := by
    rw [← CompactConvexPolygon.carrier_toConvexPolygon]; exact interior_subset hw
  have hwA : w ∈ leftHalfPlane (P.axis p s) := by
    have hcl := P.hex_subset_closure_leftHalfPlane p s hwC
    rw [closure_leftHalfPlane] at hcl
    refine hcl.resolve_right fun hrg ↦ ?_
    rw [← hrange] at hrg
    exact Set.disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine _) hwL hrg
  exact leftHalfPlane_eq_of_range_eq_and_inter hrange hwL hwA

/-! ### 3. Eight-Half-Plane Representation, Closed Disk, and Frontier of `P.pantsOctagon p` -/

/-- The primary reflection `R = geodesicReflection (P.seam p)` preserves `H 0` and `H 2`,
satisfies `H 1 ∪ R '' H 1 = Set.univ`, and sends `(P.hex p).carrier` into `H 3 ∩ H 4 ∩ H 5`. -/
private lemma reflection_seam_side_inclusions (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) :
    let R := geodesicReflection (P.seam p)
    let H := fun i : Fin 6 ↦ closure (leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic i))
    R '' H 0 = H 0 ∧ R '' H 2 = H 2 ∧
    H 1 ∪ R '' H 1 = Set.univ ∧
    R '' (P.hex p).carrier ⊆ H 3 ∧
    R '' (P.hex p).carrier ⊆ H 4 ∧
    R '' (P.hex p).carrier ⊆ H 5 := by
  intro R H
  have hsub := P.hex_side_subset p
  have hrange_of : ∀ (i : Fin 6) (k : PSL(2, ℝ)),
      (P.hex p).side i ⊆ Set.range (geodesicLine k) →
      Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic i)) =
        Set.range (geodesicLine k) := fun i k hsk ↦ by
    have h1 := P.hex_vertex_mem_side_left p i
    have h2 := P.hex_vertex_mem_side_right p i
    exact range_geodesicLine_eq_of_mem ((P.hex p).vertex_ne_vertex_add_one i)
      ((P.hex p).toConvexPolygon.side_subset_range_sideGeodesic i
        (by simpa [CompactConvexPolygon.side_toConvexPolygon] using h1))
      ((P.hex p).toConvexPolygon.side_subset_range_sideGeodesic i
        (by simpa [CompactConvexPolygon.side_toConvexPolygon] using h2))
      (hsk h1) (hsk h2)
  have hrange_seam :
      Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic 1)) =
        Set.range (geodesicLine (P.seam p)) := hrange_of 1 (P.seam p) hsub.2.1
  have hR_eq_1 : R = geodesicReflection ((P.hex p).toConvexPolygon.sideGeodesic 1) :=
    (geodesicReflection_eq_of_range_eq hrange_seam).symm
  have hH1_univ : H 1 ∪ R '' H 1 = Set.univ := by
    have himg : R '' H 1 = closure (rightHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic 1)) := by
      dsimp only [H]
      rw [hR_eq_1]
      exact ((geodesicReflection _).toHomeomorph.image_closure _).trans
        (by rw [show ⇑(geodesicReflection ((P.hex p).toConvexPolygon.sideGeodesic 1)).toHomeomorph =
          ⇑(geodesicReflection ((P.hex p).toConvexPolygon.sideGeodesic 1)) from rfl,
          geodesicReflection_image_leftHalfPlane])
    rw [himg]
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
    have huniv : z ∈ rightHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic 1) ∪
        Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic 1)) ∪
        leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic 1) := by
      rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
    rcases huniv with (hR | hA) | hL
    · exact Or.inr (subset_closure hR)
    · exact Or.inl (by dsimp only [H]; rw [closure_leftHalfPlane]; exact Or.inr hA)
    · exact Or.inl (subset_closure hL)
  have hR_ortho_pres : ∀ (s : Fin 3), AreOrthogonal (P.axis p s) (P.seam p) →
      R '' closure (leftHalfPlane (P.axis p s)) = closure (leftHalfPlane (P.axis p s)) := by
    intro s horth
    obtain ⟨u, hrange_rot⟩ := (areOrthogonal_iff_exists_range_eq (P.axis p s) (P.seam p)).1 horth
    have hR_rot : R = geodesicReflection
        (P.axis p s * ((dilation u : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))) :=
      geodesicReflection_eq_of_range_eq hrange_rot
    have hL_pres : R '' leftHalfPlane (P.axis p s) = leftHalfPlane (P.axis p s) := by
      ext z
      rcases hp : (fermiCoord (P.axis p s)).symm z with ⟨t, r⟩
      have hz_eq : fermiCoord (P.axis p s) (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hpw : (fermiCoord (P.axis p s)).symm w with ⟨tw, rw'⟩
        have hw_eq : fermiCoord (P.axis p s) (tw, rw') = w := by
          rw [← hpw, Homeomorph.apply_symm_apply]
        rw [← hw_eq, fermiCoord_mem_leftHalfPlane_iff] at hw
        rw [← hw_eq, hR_rot, geodesicReflection_rot_fermiCoord, fermiCoord_mem_leftHalfPlane_iff]
        exact hw
      · intro hz
        refine ⟨R z, ?_, geodesicReflection_geodesicReflection _ z⟩
        rw [← hz_eq, fermiCoord_mem_leftHalfPlane_iff] at hz
        rw [← hz_eq, hR_rot, geodesicReflection_rot_fermiCoord, fermiCoord_mem_leftHalfPlane_iff]
        exact hz
    exact (R.toHomeomorph.image_closure _).trans (by simpa using congrArg closure hL_pres)
  have hH0 : R '' H 0 = H 0 := by
    have h0 := P.leftHalfPlane_sideGeodesic_cuffSide p 0
    simp only [cuffSide_def] at h0
    dsimp only [H]; rw [h0]
    exact hR_ortho_pres 0
      (by rw [P.seam_def, P.axis_def]; exact areOrthogonal_left_commonPerpendicular _)
  have hH2 : R '' H 2 = H 2 := by
    have h2 := P.leftHalfPlane_sideGeodesic_cuffSide p 1
    simp only [cuffSide_def] at h2
    dsimp only [H]; rw [h2]
    exact hR_ortho_pres 1
      (by rw [P.seam_def, P.axis_def]; exact (areOrthogonal_commonPerpendicular_right _).symm)
  have hH4 : R '' (P.hex p).carrier ⊆ H 4 := by
    have h4 := P.leftHalfPlane_sideGeodesic_cuffSide p 2
    simp only [cuffSide_def] at h4
    dsimp only [H]; rw [h4]
    have h := P.pantsTiles_subset_closure_leftHalfPlane p 2 1 (one_mem _) true
    simpa [tileCarrier_def] using h
  have hR_side_sub : ∀ (s : Fin 3) (j : Fin 6) (v_seam v_j : ℍ),
      AreOrthogonal (P.axis p s) (P.seam p) →
      AreOrthogonal (P.axis p s) ((P.hex p).toConvexPolygon.sideGeodesic j) →
      v_seam ∈ Set.range (geodesicLine (P.axis p s)) →
      v_seam ∈ Set.range (geodesicLine (P.seam p)) →
      v_j ∈ Set.range (geodesicLine (P.axis p s)) →
      v_j ∈ Set.range (geodesicLine ((P.hex p).toConvexPolygon.sideGeodesic j)) →
      v_j ∈ leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic 1) →
      v_seam ∈ leftHalfPlane ((P.hex p).toConvexPolygon.sideGeodesic j) →
      R '' (P.hex p).carrier ⊆ H j := by
    intro s j v_seam v_j horthS horthJ hvSA hvSS hvJA hvJJ hvJ_in_1 hvS_in_j
    let l := P.axis p s
    let g1 := (P.hex p).toConvexPolygon.sideGeodesic 1
    let gj := (P.hex p).toConvexPolygon.sideGeodesic j
    obtain ⟨uS, huS⟩ := hvSA
    obtain ⟨uJ, huJ⟩ := hvJA
    have horth1 : AreOrthogonal l g1 :=
      (areOrthogonal_of_range_eq rfl hrange_seam).2 horthS
    have hne_u : uS ≠ uJ := by
      intro h; subst h
      have hv_eq : v_seam = v_j := huS.symm.trans huJ
      rw [hv_eq, ← hrange_seam] at hvSS
      exact Set.disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine g1) hvJ_in_1 hvSS
    obtain ⟨u_rot, hrange_rot⟩ := (areOrthogonal_iff_exists_range_eq l (P.seam p)).1 horthS
    have hu_rot_eq : u_rot = uS := by
      have h1 := orthoInter_eq_of_mem horthS ⟨u_rot, rfl⟩
        (hrange_rot ▸ ⟨0, by rw [← fermiCoord_eq_geodesicLine_rot, fermiCoord_zero_snd]⟩)
      have h2 := orthoInter_eq_of_mem horthS ⟨uS, rfl⟩ (huS ▸ hvSS)
      exact (isometry_geodesicLine l).injective (h1.trans h2.symm)
    rw [hu_rot_eq] at hrange_rot
    have hR_rot : R = geodesicReflection
        (l * ((dilation uS : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))) :=
      geodesicReflection_eq_of_range_eq hrange_rot
    obtain ⟨tS1, htS1⟩ := hrange_seam.symm ▸ hvSS
    obtain ⟨tJj, htJj⟩ := hvJJ
    have hL1_iff : ∀ t r : ℝ, fermiCoord l (t, r) ∈ leftHalfPlane g1 ↔
        if uS < uJ then uS < t else t < uS := by
      intro t r
      split_ifs with hlt
      · exact ortho_fermiCoord_mem_leftHalfPlane_pos horth1.symm (huS.trans htS1.symm) hlt
          (huJ.symm ▸ hvJ_in_1) t r
      · have hgt : uJ < uS := lt_of_le_of_ne (not_lt.1 hlt) hne_u.symm
        exact ortho_fermiCoord_mem_leftHalfPlane_neg horth1.symm (huS.trans htS1.symm) hgt
          (huJ.symm ▸ hvJ_in_1) t r
    have hLj_iff : ∀ t r : ℝ, fermiCoord l (t, r) ∈ leftHalfPlane gj ↔
        if uS < uJ then t < uJ else uJ < t := by
      intro t r
      split_ifs with hlt
      · exact ortho_fermiCoord_mem_leftHalfPlane_neg horthJ.symm (huJ.trans htJj.symm) hlt
          (huS.symm ▸ hvS_in_j) t r
      · have hgt : uJ < uS := lt_of_le_of_ne (not_lt.1 hlt) hne_u.symm
        exact ortho_fermiCoord_mem_leftHalfPlane_pos horthJ.symm (huJ.trans htJj.symm) hgt
          (huS.symm ▸ hvS_in_j) t r
    rintro _ ⟨z, hz, rfl⟩
    have hz_cl1 : z ∈ H 1 := by
      have hz' : z ∈ (P.hex p).toConvexPolygon.carrier := by
        simpa [CompactConvexPolygon.carrier_toConvexPolygon] using hz
      rw [ConvexPolygon.carrier_def] at hz'
      exact Set.mem_iInter.1 hz' 1
    rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
    have hz_eq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have ht_side : if uS < uJ then uS ≤ t else t ≤ uS := by
      split_ifs with hlt
      · by_contra hlt'; push Not at hlt'
        have hopen : IsOpen {w : ℍ | ((fermiCoord l).symm w).1 < uS} :=
          isOpen_Iio.preimage (continuous_fst.comp (fermiCoord l).symm.continuous)
        have hmem : z ∈ {w : ℍ | ((fermiCoord l).symm w).1 < uS} := by
          simp only [Set.mem_ofPred_eq, hp]; exact hlt'
        obtain ⟨y, hyU, hyL⟩ := mem_closure_iff.1 hz_cl1 _ hopen hmem
        rcases hpy : (fermiCoord l).symm y with ⟨ty, ry⟩
        have hy_eq : fermiCoord l (ty, ry) = y := by rw [← hpy, Homeomorph.apply_symm_apply]
        simp only [Set.mem_ofPred_eq, hpy] at hyU
        have hty := (hL1_iff ty ry).1 (hy_eq.symm ▸ hyL)
        simp only [hlt, ↓reduceIte] at hty; linarith
      · by_contra hgt'; push Not at hgt'
        have hopen : IsOpen {w : ℍ | uS < ((fermiCoord l).symm w).1} :=
          isOpen_Ioi.preimage (continuous_fst.comp (fermiCoord l).symm.continuous)
        have hmem : z ∈ {w : ℍ | uS < ((fermiCoord l).symm w).1} := by
          simp only [Set.mem_ofPred_eq, hp]; exact hgt'
        obtain ⟨y, hyU, hyL⟩ := mem_closure_iff.1 hz_cl1 _ hopen hmem
        rcases hpy : (fermiCoord l).symm y with ⟨ty, ry⟩
        have hy_eq : fermiCoord l (ty, ry) = y := by rw [← hpy, Homeomorph.apply_symm_apply]
        simp only [Set.mem_ofPred_eq, hpy] at hyU
        have hty := (hL1_iff ty ry).1 (hy_eq.symm ▸ hyL)
        simp only [hlt, ↓reduceIte] at hty; linarith
    rw [← hz_eq, hR_rot, geodesicReflection_rot_fermiCoord]
    refine subset_closure ((hLj_iff (2 * uS - t) r).2 ?_)
    split_ifs at ht_side ⊢ with hlt
    · linarith
    · have hgt : uJ < uS := lt_of_le_of_ne (not_lt.1 hlt) hne_u.symm
      linarith
  have hH3 : R '' (P.hex p).carrier ⊆ H 3 := by
    have hrange3 := hrange_of 3 _ hsub.2.2.2.1
    exact hR_side_sub 1 3 ((P.hex p).vertex 2) ((P.hex p).vertex 3)
      (by rw [P.seam_def, P.axis_def]; exact (areOrthogonal_commonPerpendicular_right _).symm)
      ((areOrthogonal_of_range_eq rfl hrange3).2
        (by rw [P.axis_def]; exact areOrthogonal_left_commonPerpendicular _))
      (hsub.2.2.1 (P.hex_vertex_mem_side_left p 2))
      (hsub.2.1 (P.hex_vertex_mem_side_right p 1))
      (hsub.2.2.1 (P.hex_vertex_mem_side_right p 2))
      (hrange3.symm ▸ hsub.2.2.2.1 (P.hex_vertex_mem_side_left p 3))
      (P.hex_vertex_mem_leftHalfPlane p (by decide) (by decide))
      (P.hex_vertex_mem_leftHalfPlane p (by decide) (by decide))
  have hH5 : R '' (P.hex p).carrier ⊆ H 5 := by
    have hrange5 := hrange_of 5 _ hsub.2.2.2.2.2
    exact hR_side_sub 0 5 ((P.hex p).vertex 1) ((P.hex p).vertex 0)
      (by rw [P.seam_def, P.axis_def]; exact areOrthogonal_left_commonPerpendicular _)
      ((areOrthogonal_of_range_eq rfl hrange5).2
        (by rw [P.axis_def]; exact (areOrthogonal_commonPerpendicular_right _).symm))
      (hsub.1 (P.hex_vertex_mem_side_right p 0))
      (hsub.2.1 (P.hex_vertex_mem_side_left p 1))
      (hsub.1 (P.hex_vertex_mem_side_left p 0))
      (hrange5.symm ▸ hsub.2.2.2.2.2 (P.hex_vertex_mem_side_right p 5))
      (P.hex_vertex_mem_leftHalfPlane p (by decide) (by decide))
      (P.hex_vertex_mem_leftHalfPlane p (by decide) (by decide))
  exact ⟨hH0, hH2, hH1_univ, hH3, hH4, hH5⟩

/-- `P.pantsOctagon p` is an intersection of eight closed hyperbolic half-planes. -/
theorem pantsOctagon_eq_iInter_eight (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι) :
    ∃ g : Fin 8 → PSL(2, ℝ),
      P.pantsOctagon p = ⋂ j : Fin 8, closure (leftHalfPlane (g j)) := by
  let R := geodesicReflection (P.seam p)
  let sideG := (P.hex p).toConvexPolygon.sideGeodesic
  let H := fun i : Fin 6 ↦ closure (leftHalfPlane (sideG i))
  obtain ⟨hH0, hH2, hH1_univ, hH3, hH4, hH5⟩ := P.reflection_seam_side_inclusions p
  change R '' H 0 = H 0 at hH0
  change R '' H 2 = H 2 at hH2
  have hhex_eq : (P.hex p).carrier = ⋂ i : Fin 6, H i := by
    rw [← CompactConvexPolygon.carrier_toConvexPolygon, ConvexPolygon.carrier_def]
  have hR_invol : ∀ S : Set ℍ, R '' (R '' S) = S := fun S ↦ by
    ext z; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [geodesicReflection_geodesicReflection],
      fun hz ↦ ⟨R z, ⟨z, hz, rfl⟩, geodesicReflection_geodesicReflection _ z⟩⟩
  let Q : Set ℍ := H 0 ∩ H 2 ∩ H 3 ∩ H 4 ∩ H 5 ∩ (R '' H 3) ∩ (R '' H 4) ∩ (R '' H 5)
  have hRQ : R '' Q = Q := by
    ext z
    constructor
    · rintro ⟨w, ⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h3⟩, h4⟩, h5⟩, hr3⟩, hr4⟩, hr5⟩, rfl⟩
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨w, h3, rfl⟩⟩, ⟨w, h4, rfl⟩⟩, ⟨w, h5, rfl⟩⟩
      · rw [← hH0]; exact ⟨w, h0, rfl⟩
      · rw [← hH2]; exact ⟨w, h2, rfl⟩
      · rw [← hR_invol (H 3)]; exact ⟨w, hr3, rfl⟩
      · rw [← hR_invol (H 4)]; exact ⟨w, hr4, rfl⟩
      · rw [← hR_invol (H 5)]; exact ⟨w, hr5, rfl⟩
    · intro hz
      refine ⟨R z, ?_, geodesicReflection_geodesicReflection _ z⟩
      rcases hz with ⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h3⟩, h4⟩, h5⟩, hr3⟩, hr4⟩, hr5⟩
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨z, h3, rfl⟩⟩, ⟨z, h4, rfl⟩⟩, ⟨z, h5, rfl⟩⟩
      · rw [← hH0]; exact ⟨z, h0, rfl⟩
      · rw [← hH2]; exact ⟨z, h2, rfl⟩
      · rw [← hR_invol (H 3)]; exact ⟨z, hr3, rfl⟩
      · rw [← hR_invol (H 4)]; exact ⟨z, hr4, rfl⟩
      · rw [← hR_invol (H 5)]; exact ⟨z, hr5, rfl⟩
  have hhex_sub_Q : (P.hex p).carrier ⊆ Q := by
    intro z hz
    have hhi : ∀ i : Fin 6, z ∈ H i := fun i ↦ Set.mem_iInter.1 (hhex_eq ▸ hz) i
    have hRz : R z ∈ R '' (P.hex p).carrier := ⟨z, hz, rfl⟩
    have hz_eq : z = R (R z) := (geodesicReflection_geodesicReflection _ z).symm
    exact ⟨⟨⟨⟨⟨⟨⟨hhi 0, hhi 2⟩, hhi 3⟩, hhi 4⟩, hhi 5⟩,
      hz_eq ▸ ⟨R z, hH3 hRz, rfl⟩⟩, hz_eq ▸ ⟨R z, hH4 hRz, rfl⟩⟩, hz_eq ▸ ⟨R z, hH5 hRz, rfl⟩⟩
  have hoct_eq_Q : P.pantsOctagon p = Q := by
    rw [pantsOctagon_def, tileCarrier_def, tileCarrier_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Set.Subset.antisymm ?_ ?_
    · rintro z (hz | hz)
      · exact hhex_sub_Q hz
      · rw [← hRQ]; exact Set.image_mono hhex_sub_Q hz
    · intro z hz
      have hmem1 : z ∈ H 1 ∪ R '' H 1 := hH1_univ.symm ▸ Set.mem_univ z
      rcases hmem1 with h1 | h1R
      · left
        rw [hhex_eq]; refine Set.mem_iInter.2 fun i ↦ ?_
        rcases hz with ⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩
        fin_cases i <;> assumption
      · right
        have hRzQ : R z ∈ Q := hRQ ▸ ⟨z, hz, rfl⟩
        have hRz1 : R z ∈ H 1 := by
          obtain ⟨y, hy1, hyEq⟩ := h1R
          rw [← hyEq, geodesicReflection_geodesicReflection]; exact hy1
        have hRz_hex : R z ∈ (P.hex p).carrier := by
          rw [hhex_eq]; refine Set.mem_iInter.2 fun i ↦ ?_
          rcases hRzQ with ⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩
          fin_cases i <;> assumption
        exact ⟨R z, hRz_hex, geodesicReflection_geodesicReflection _ z⟩
  let refG : Fin 6 → PSL(2, ℝ) := fun i ↦ P.seam p * pslConjJ ((P.seam p)⁻¹ * sideG i) * pslS
  have hR_H : ∀ i : Fin 6, R '' H i = closure (leftHalfPlane (refG i)) := fun i ↦
    geodesicReflection_image_closure_leftHalfPlane (P.seam p) (sideG i)
  let g : Fin 8 → PSL(2, ℝ) := fun j ↦
    match j with
    | ⟨0, _⟩ => sideG 0 | ⟨1, _⟩ => sideG 2 | ⟨2, _⟩ => sideG 3
    | ⟨3, _⟩ => sideG 4 | ⟨4, _⟩ => sideG 5 | ⟨5, _⟩ => refG 3
    | ⟨6, _⟩ => refG 4 | ⟨7, _⟩ => refG 5
  refine ⟨g, ?_⟩
  rw [hoct_eq_Q]
  ext z
  simp only [Q, Set.mem_inter_iff, Set.mem_iInter, hR_H]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h3⟩, h4⟩, h5⟩, hr3⟩, hr4⟩, hr5⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩

/-- `P.pantsOctagon p` is homeomorphic to `closedBall (0 : ℂ) 1` matching `sphere (0 : ℂ) 1` with
`frontier (P.pantsOctagon p)`. -/
theorem exists_homeomorph_closedBall_pantsOctagon (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ P.pantsOctagon p,
      ∀ u : closedBall (0 : ℂ) 1,
        (u : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (e u : ℍ) ∈ frontier (P.pantsOctagon p) := by
  obtain ⟨g, hOct⟩ := P.pantsOctagon_eq_iInter_eight p
  let s : Set ℂ := parabolaMap '' P.pantsOctagon p
  have hf := isOpenEmbedding_parabolaMap
  have hc : Convex ℝ s := by
    dsimp only [s]; rw [hOct]
    exact convex_parabolaMap_image_iInter_closure_leftHalfPlane g
  have hcompact : IsCompact s := (P.isCompact_pantsOctagon p).image hf.continuous
  have hne : (interior s).Nonempty := by
    have hP : (interior (P.hex p).carrier).Nonempty := by
      simpa only [CompactConvexPolygon.carrier_toConvexPolygon] using
        (P.hex p).toConvexPolygon.nonempty_interior_carrier
    have hO : (interior (P.pantsOctagon p)).Nonempty :=
      hP.mono (interior_mono fun z hz ↦ by
        rw [pantsOctagon_def, tileCarrier_def]; exact Or.inl hz)
    exact (hO.image parabolaMap).mono (hf.isOpenMap.image_interior_subset _)
  obtain ⟨h, hi, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hcompact.isBounded
  have hs : h '' s = closedBall (0 : ℂ) 1 := by
    rwa [hcompact.isClosed.closure_eq] at hcl
  have himage : (h ∘ parabolaMap) '' P.pantsOctagon p = closedBall (0 : ℂ) 1 := by
    rw [image_comp]; exact hs
  let e_fwd : P.pantsOctagon p ≃ₜ closedBall (0 : ℂ) 1 :=
    ((h.isEmbedding.comp hf.isEmbedding).homeomorphImage (P.pantsOctagon p)).trans
      (Homeomorph.setCongr himage)
  have he_fwd (z : P.pantsOctagon p) : (e_fwd z : ℂ) = h (parabolaMap z) := rfl
  have hprefr : parabolaMap ⁻¹' frontier s = frontier (P.pantsOctagon p) := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      hf.injective.preimage_image]
  refine ⟨e_fwd.symm, fun u ↦ ?_⟩
  have h1 : (u : ℂ) = h (parabolaMap (e_fwd.symm u : ℍ)) := by
    rw [← he_fwd, Homeomorph.apply_symm_apply]
  rw [h1, ← hfr, h.injective.mem_set_image]
  exact Set.ext_iff.mp hprefr (e_fwd.symm u : ℍ)

/-- The frontier of `P.pantsOctagon p` is contained in `(interior (P.pantsCover p))ᶜ` together
with the `P.pantsGroup p`-translates of `P.seamSegment p 1` and `P.seamSegment p 2`. -/
theorem frontier_pantsOctagon_subset (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι) :
    frontier (P.pantsOctagon p) ⊆ (interior (P.pantsCover p))ᶜ ∪
      (⋃ g : P.pantsGroup p, g • P.seamSegment p 1) ∪
      (⋃ g : P.pantsGroup p, g • P.seamSegment p 2) := by
  intro z hz
  let R := geodesicReflection (P.seam p)
  have hfr_sub : frontier (P.pantsOctagon p) ⊆
      frontier (P.hex p).carrier ∪ R '' frontier (P.hex p).carrier := by
    rw [pantsOctagon_def, tileCarrier_def, tileCarrier_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro w hw
    rcases frontier_union_subset _ _ hw with ⟨hwF, _⟩ | ⟨_, hwT⟩
    · exact Or.inl hwF
    · right
      exact (R.toHomeomorph.image_frontier (P.hex p).carrier).symm ▸ hwT
  have hfr_hex : frontier (P.hex p).carrier = ⋃ i : Fin 6, (P.hex p).side i := by
    simpa only [CompactConvexPolygon.carrier_toConvexPolygon,
      CompactConvexPolygon.side_toConvexPolygon] using (P.hex p).toConvexPolygon.frontier_carrier
  have hsub := P.hex_side_subset p
  have hgluing := P.reflection_gluing p
  have hmem_cuff_out : ∀ (γ : Γ) (s : Fin 3), γ ∈ P.pantsSubgroup p →
      z ∈ (γ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) →
      z ∉ interior (P.pantsCover p) := fun γ s hγ hax ↦ by
    have hfr : z ∈ frontier (P.pantsCover p) := by
      rw [P.frontier_pantsCover_eq_iUnion_axes p]
      exact Set.mem_iUnion₂.2 ⟨⟨γ, hγ⟩, s, hax⟩
    exact hfr.2
  have hside1_elim : ∀ w ∈ (P.hex p).side 1, z = w →
      z ∈ (interior (P.pantsCover p))ᶜ := by
    intro w hw hzw
    subst hzw
    by_cases hcuff : ∃ s : Fin 3, z ∈ (P.hex p).side (cuffSide s)
    · obtain ⟨s, hs⟩ := hcuff
      refine hmem_cuff_out 1 s (one_mem _) ?_
      rw [OneMemClass.coe_one, one_smul]
      fin_cases s
      · exact hsub.1 (by simpa [cuffSide_def] using hs)
      · exact hsub.2.2.1 (by simpa [cuffSide_def] using hs)
      · exact hsub.2.2.2.2.1 (by simpa [cuffSide_def] using hs)
    · exfalso
      have hzC : z ∈ (P.hex p).carrier := (P.hex p).side_subset_carrier 1 hw
      have hstar_sub : P.starTiles ⟨1, p, false, ⟨z, hzC⟩⟩ ⊆
          ({(1, p, false), (1, p, true)} : Set (Γ × ι × Bool)) := by
        rw [(P.starTiles_seam_only 1 p false ⟨z, hzC⟩ 0
          (by simpa [seamSide_def] using hw) hcuff).1]
        simp [seamShift_def]
      have hoct_tu : P.pantsOctagon p =
          ⋃ idx ∈ ({(1, p, false), (1, p, true)} : Set (Γ × ι × Bool)),
            (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2 := by
        ext y
        simp only [pantsOctagon_def, Set.mem_union, Set.mem_iUnion,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hF | hT)
          · exact ⟨(1, p, false), Or.inl rfl, by simpa using hF⟩
          · exact ⟨(1, p, true), Or.inr rfl, by simpa using hT⟩
        · rintro ⟨_, rfl | rfl, hy⟩
          · exact Or.inl (by simpa using hy)
          · exact Or.inr (by simpa using hy)
      have hint : z ∈ interior (P.pantsOctagon p) := by
        rw [hoct_tu]
        simpa [P.sourceMap_false] using P.mem_interior_tileUnion_of_starTiles_subset hstar_sub
      exact hz.2 hint
  have hrefl_cuff : ∀ (s : Fin 3) (x : ℍ), x ∈ Set.range (geodesicLine (P.axis p s)) →
      R x ∈ (P.cuffBase p s true : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) := by
    intro s x ⟨u, hu⟩
    have h1 := P.sourceMap_cuffSide_true p s u
    rw [hu] at h1
    have h2 : R x = (P.cuffBase p s true : PSL(2, ℝ)) • geodesicLine (P.axis p s) _ :=
      inv_smul_eq_iff.1 h1
    exact ⟨_, ⟨_, rfl⟩, h2.symm⟩
  have hcuffBase_mem : ∀ s : Fin 3, P.cuffBase p s true ∈ P.pantsSubgroup p := fun s ↦ by
    fin_cases s <;> simp [cuffBase_def, P.gen_mem_pantsSubgroup p 0]
  rcases hfr_sub hz with hF | ⟨x, hx, rfl⟩
  · rw [hfr_hex, Set.mem_iUnion] at hF
    obtain ⟨i, hi⟩ := hF
    fin_cases i
    · exact Or.inl (Or.inl (hmem_cuff_out 1 0 (one_mem _) (by simpa using hsub.1 hi)))
    · exact Or.inl (Or.inl (hside1_elim z hi rfl))
    · exact Or.inl (Or.inl (hmem_cuff_out 1 1 (one_mem _) (by simpa using hsub.2.2.1 hi)))
    · refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨1, ?_⟩))
      simpa [seamSegment_def, seamSide_def] using hi
    · exact Or.inl (Or.inl (hmem_cuff_out 1 2 (one_mem _) (by simpa using hsub.2.2.2.2.1 hi)))
    · refine Or.inr (Set.mem_iUnion.2 ⟨1, ?_⟩)
      simpa [seamSegment_def, seamSide_def] using hi
  · rw [hfr_hex, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    fin_cases i
    · exact Or.inl (Or.inl (hmem_cuff_out _ 0 (hcuffBase_mem 0) (hrefl_cuff 0 x (hsub.1 hi))))
    · obtain ⟨t, ht⟩ := hsub.2.1 hi
      have hfix : R x = x := by rw [← ht]; exact geodesicReflection_geodesicLine (P.seam p) t
      exact Or.inl (Or.inl (hside1_elim x hi hfix))
    · exact Or.inl (Or.inl (hmem_cuff_out _ 1 (hcuffBase_mem 1) (hrefl_cuff 1 x (hsub.2.2.1 hi))))
    · have hmemG : (((P.gen p 1)⁻¹ : Γ) : PSL(2, ℝ)) ∈ P.pantsGroup p :=
        (P.mem_pantsGroup_iff p _).2 ⟨(P.gen p 1)⁻¹, inv_mem (P.gen_mem_pantsSubgroup p 1), rfl⟩
      refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨_, hmemG⟩, ?_⟩))
      refine ⟨x, by simpa [seamSegment_def, seamSide_def] using hi, ?_⟩
      exact hgluing.2.1 x hi
    · exact Or.inl (Or.inl (hmem_cuff_out _ 2 (hcuffBase_mem 2)
        (hrefl_cuff 2 x (hsub.2.2.2.2.1 hi))))
    · have hmemG : ((P.gen p 0 : Γ) : PSL(2, ℝ)) ∈ P.pantsGroup p :=
        (P.mem_pantsGroup_iff p _).2 ⟨P.gen p 0, P.gen_mem_pantsSubgroup p 0, rfl⟩
      refine Or.inr (Set.mem_iUnion.2 ⟨⟨_, hmemG⟩, ?_⟩)
      refine ⟨x, by simpa [seamSegment_def, seamSide_def] using hi, ?_⟩
      exact (inv_smul_eq_iff.1 (hgluing.1 x hi)).symm

end PantsDecomposition

end TauCeti.UpperHalfPlane
