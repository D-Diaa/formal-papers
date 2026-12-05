module

public import PaperLib.Geometry.Hyperbolic.Triangulation
public import PaperLib.Geometry.Hyperbolic.LambertQuad

import PaperLib.Topology.SurfaceMappingClass.KleinDisk
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.DoubleTriangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.DoubleTriangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Tessellation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Triangle.Group
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.FromTo
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection
import Mathlib.Analysis.Convex.Combination

/-!
# Equilateral Hyperbolic Triangulations from `(2, 3, k)` Triangle Groups

Regular degree-`k` equilateral hyperbolic triangulations of the Beltrami–Klein disk (`k ≥ 7`) from
`(2, 3, k)` Fuchsian triangle groups:

* `uhpToKlein` / `uhpToKleinEquiv`: isometric homeomorphism `UpperHalfPlane ≃ₜ KleinBall E₂`
  via the hyperboloid model, matching `kleinHomeomorph` up to a `90°` planar rotation.
* `equilateralHyperbolicTriangulation`: locally finite `HyperbolicTriangulation` from the
  `(2, 3, k)` group `P.triangleGroup` on equilateral triangles tiled by three copies of
  `doubleTriangle`.
* `equilateralHyperbolicTriangulation_degree`, `_interiorAngle`, `_edgeLength`: uniform degree
  `k`, interior angles `2 * π / k`, and edge length `hyperbolicEquilateralSide (2 * π / k)`.

All results are proved under standard Lean axioms.

## Main declarations

* `HyperbolicGeometry.uhpToKlein`, `HyperbolicGeometry.uhpToKleinEquiv`,
  `HyperbolicGeometry.dist_uhpToKlein`, `HyperbolicGeometry.uhpToKlein_symm_toHyperboloid`,
  `HyperbolicGeometry.equilateralHyperbolicTriangulation`,
  `HyperbolicGeometry.equilateralHyperbolicTriangulation_degree`,
  `HyperbolicGeometry.equilateralHyperbolicTriangulation_interiorAngle`,
  `HyperbolicGeometry.equilateralHyperbolicTriangulation_edgeLength`
-/

public section

noncomputable section

namespace HyperbolicGeometry

open Set
open scoped Pointwise Real MatrixGroups InnerProductSpace
open TauCeti.UpperHalfPlane (ConvexPolygon leftHalfPlane extLeftHalfPlane geodesicFromTo
  geodesicLine geodesicBetween geodesicReflection geodesicReflectionComp extGeodesicReflection
  extGeodesicSegment kleinHomeomorph cayleyBoundary kleinHomeomorph_im kleinHomeomorph_re
  image_kleinHomeomorph_geodesicSegment mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos
  mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero closure_leftHalfPlane
  inl_mem_extLeftHalfPlane_iff geodesicReflectionComp_smul_eq_extGeodesicReflection
  geodesicReflectionComp_smul extGeodesicReflection_inl geodesicReflection_geodesicReflection
  geodesicReflection_apply_eq_self_iff orientedAngle_smul orientedAngle_sign_eq_zero_iff
  dist_geodesicLine geodesicLine_geodesicBetween_zero geodesicBetween_swap geodesicLine_mul_pslS
  geodesicLine_mul_dilation eq_geodesicBetween_of_geodesicLine_eq
  geodesicLine_geodesicBetween_dist disjoint_leftHalfPlane_range_geodesicLine
  leftHalfPlane_geodesicFromTo_inl_inl smul_geodesicSegment smul_leftHalfPlane
  geodesicBetween_smul extGeodesicReflection_injective
  extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff leftHalfPlane_geodesicFromTo_smul
  geodesicReflection_mem_closure_leftHalfPlane_geodesicFromTo_iff extGeodesicSegment_inl_inl
  geodesicReflectionComp_inv vertexAngle_inl_inl_inl interiorAngle_smul)

open PaperLib.Geometry.Hyperbolic

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev KB := KleinBall E₂

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-! ### Section 1: Isometric Beltrami–Klein Bridge from the Upper Half-Plane -/

/-- The isometric map from `UpperHalfPlane` to `KleinBall (EuclideanSpace ℝ (Fin 2))`,
defined by composing the upper-half-plane-to-hyperboloid equivalence with `hyperboloidToKlein`. -/
def uhpToKlein (z : UpperHalfPlane) : KleinBall (EuclideanSpace ℝ (Fin 2)) :=
  hyperboloidToKlein
    (HyperboloidSpace.ofHyperboloid (BirkhoffGeometry.upperHalfPlaneToHyperboloid z))

/-- Definitional unfolding of `uhpToKlein`. -/
theorem uhpToKlein_def (z : UpperHalfPlane) :
    uhpToKlein z = hyperboloidToKlein (HyperboloidSpace.ofHyperboloid
      (BirkhoffGeometry.upperHalfPlaneToHyperboloid z)) := by rfl

/-- Applying `hyperboloidToKlein.symm` to `uhpToKlein z` recovers
`BirkhoffGeometry.upperHalfPlaneToHyperboloid z`. -/
@[simp] theorem uhpToKlein_symm_toHyperboloid (z : UpperHalfPlane) :
    (hyperboloidToKlein.symm (uhpToKlein z)).toHyperboloid =
      BirkhoffGeometry.upperHalfPlaneToHyperboloid z := by simp [uhpToKlein]

/-- `uhpToKlein` preserves hyperbolic distance. -/
theorem dist_uhpToKlein (z w : UpperHalfPlane) :
    dist (uhpToKlein z) (uhpToKlein w) = dist z w := by
  rw [uhpToKlein_def, uhpToKlein_def, hyperboloidToKlein.dist_eq,
    HyperboloidSpace.dist_ofHyperboloid,
    BirkhoffGeometry.hyperboloidDist_upperHalfPlaneToHyperboloid]

/-- `uhpToKlein` is an isometry. -/
theorem isometry_uhpToKlein : Isometry uhpToKlein := Isometry.of_dist_eq dist_uhpToKlein

/-- `uhpToKlein` is bijective. -/
theorem uhpToKlein_bijective : Function.Bijective uhpToKlein :=
  hyperboloidToKlein.bijective.comp (HyperboloidSpace.ofHyperboloid.bijective.comp
    BirkhoffGeometry.upperHalfPlaneToHyperboloid.bijective)

private abbrev toE₂ (z : UpperHalfPlane) : E₂ := (uhpToKlein z).toBall.1

private lemma toE₂_inj : Function.Injective toE₂ :=
  fun _ _ h ↦ uhpToKlein_bijective.injective (KleinBall.ext h)

/-- The isometric homeomorphism `UpperHalfPlane ≃ₜ KleinBall (EuclideanSpace ℝ (Fin 2))`
induced by `uhpToKlein`. -/
def uhpToKleinEquiv : UpperHalfPlane ≃ₜ KleinBall (EuclideanSpace ℝ (Fin 2)) :=
  (IsometryEquiv.mk (Equiv.ofBijective uhpToKlein uhpToKlein_bijective)
    isometry_uhpToKlein).toHomeomorph

/-- `uhpToKleinEquiv` evaluates to `uhpToKlein`. -/
@[simp] theorem uhpToKleinEquiv_apply (z : UpperHalfPlane) :
    uhpToKleinEquiv z = uhpToKlein z := by rfl

/-- `uhpToKleinEquiv.symm` is a right inverse of `uhpToKlein`. -/
@[simp] theorem uhpToKlein_uhpToKleinEquiv_symm
    (u : KleinBall (EuclideanSpace ℝ (Fin 2))) :
    uhpToKlein (uhpToKleinEquiv.symm u) = u := uhpToKleinEquiv.apply_symm_apply u

/-- `uhpToKleinEquiv.symm` is a left inverse of `uhpToKlein`. -/
@[simp] theorem uhpToKleinEquiv_symm_uhpToKlein (z : UpperHalfPlane) :
    uhpToKleinEquiv.symm (uhpToKlein z) = z := uhpToKleinEquiv.symm_apply_apply z

private def complexToE2Rot : ℂ ≃ₗᵢ[ℝ] E₂ where
  toFun c := WithLp.toLp 2 ![-c.im, c.re]
  invFun v := ⟨v 1, -v 0⟩
  map_add' _ _ := e2_ext (by simp; ring) (by simp)
  map_smul' _ _ := e2_ext (by simp) (by simp)
  left_inv _ := Complex.ext (by simp) (by simp)
  right_inv _ := e2_ext (by simp) (by simp)
  norm_map' c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, Complex.sq_norm, Complex.normSq_apply]
    simp [dotProduct, Fin.sum_univ_two]; ring

private lemma complexToE2Rot_kleinHomeomorph (z : UpperHalfPlane) :
    complexToE2Rot (kleinHomeomorph z : ℂ) = toE₂ z := by
  have him : 0 < z.im := z.im_pos; have hden : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
  have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hval (i : Fin 2) : (uhpToKlein z).toBall.1 i =
      ((BirkhoffGeometry.upperHalfPlaneToHyperboloid z : ℝ × E₂).1)⁻¹ *
        (BirkhoffGeometry.upperHalfPlaneToHyperboloid z : ℝ × E₂).2 i := by
    rw [uhpToKlein_def, val_hyperboloidToKlein, PiLp.smul_apply, smul_eq_mul]; rfl
  apply e2_ext
  · change -(kleinHomeomorph z : ℂ).im = (uhpToKlein z).toBall.1 0
    rw [hval, kleinHomeomorph_im, BirkhoffGeometry.upperHalfPlaneToHyperboloid_fst,
      BirkhoffGeometry.upperHalfPlaneToHyperboloid_snd_zero, hns]; field_simp [him.ne', hden.ne']
  · change (kleinHomeomorph z : ℂ).re = (uhpToKlein z).toBall.1 1
    rw [hval, kleinHomeomorph_re, BirkhoffGeometry.upperHalfPlaneToHyperboloid_fst,
      BirkhoffGeometry.upperHalfPlaneToHyperboloid_snd_one, hns]; field_simp [him.ne', hden.ne']

private lemma image_uhpToKlein_geodesicSegment (z₁ z₂ : UpperHalfPlane) :
    toE₂ '' UpperHalfPlane.geodesicSegment z₁ z₂ = segment ℝ (toE₂ z₁) (toE₂ z₂) := by
  have hfun : toE₂ = complexToE2Rot ∘ (fun z : UpperHalfPlane ↦ (kleinHomeomorph z : ℂ)) :=
    funext fun z ↦ (complexToE2Rot_kleinHomeomorph z).symm
  rw [hfun, image_comp, image_kleinHomeomorph_geodesicSegment]
  simpa [complexToE2Rot_kleinHomeomorph] using
    image_segment ℝ complexToE2Rot.toLinearEquiv.toAffineEquiv.toAffineMap
      (kleinHomeomorph z₁ : ℂ) (kleinHomeomorph z₂ : ℂ)

private def cross2AffineMap (g : PSL(2, ℝ)) : ℂ →ᵃ[ℝ] ℝ :=
  let a : ℂ := cayleyBoundary (g • (OnePoint.infty : OnePoint ℝ))
  let b : ℂ := cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ))
  { toFun := fun u ↦ TauCeti.cross2 (a - b) (u - b)
    linear :=
      { toFun := fun w ↦ TauCeti.cross2 (a - b) w
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }
    map_vadd' := fun _ _ ↦ by simp; ring }

private lemma cross2AffineMap_pos_iff (g : PSL(2, ℝ)) (z : UpperHalfPlane) :
    0 < cross2AffineMap g (kleinHomeomorph z : ℂ) ↔ z ∈ leftHalfPlane g := by
  simpa [cross2AffineMap] using (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos g z).symm

private lemma cross2AffineMap_eq_zero_iff (g : PSL(2, ℝ)) (z : UpperHalfPlane) :
    cross2AffineMap g (kleinHomeomorph z : ℂ) = 0 ↔ z ∈ Set.range (geodesicLine g) := by
  simpa [cross2AffineMap] using
    (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero g z).symm

private lemma cross2AffineMap_nonneg_iff (g : PSL(2, ℝ)) (z : UpperHalfPlane) :
    0 ≤ cross2AffineMap g (kleinHomeomorph z : ℂ) ↔ z ∈ closure (leftHalfPlane g) := by
  rw [closure_leftHalfPlane, Set.mem_union, ← cross2AffineMap_pos_iff,
    ← cross2AffineMap_eq_zero_iff, le_iff_lt_or_eq]; simp only [eq_comm (a := (0 : ℝ))]

private lemma image_uhpToKlein_convexPolygon_three
    (Q : ConvexPolygon 3) {v : Fin 3 → UpperHalfPlane} (hv : ∀ i, Q.vertex i = .inl (v i)) :
    (toE₂ '' Q.carrier = convexHull ℝ ({toE₂ (v 0), toE₂ (v 1), toE₂ (v 2)} : Set E₂) ∧
      AffineIndependent ℝ (fun i : Fin 3 ↦ toE₂ (v i))) ∧
      (∀ z ∈ interior Q.carrier, ∃ t : Fin 3 → ℝ, (∀ j, 0 < t j) ∧ ∑ j, t j = 1 ∧
        toE₂ z = ∑ j, t j • toE₂ (v j)) := by
  let φ : UpperHalfPlane → ℂ := fun z ↦ (kleinHomeomorph z : ℂ)
  let c : Fin 3 → ℂ := fun i ↦ φ (v i)
  let L : Fin 3 → (ℂ →ᵃ[ℝ] ℝ) := fun i ↦ cross2AffineMap (Q.sideGeodesic i)
  have hL_self (i : Fin 3) : L i (c i) = 0 := (cross2AffineMap_eq_zero_iff _ _).mpr
    (Q.side_subset_range_sideGeodesic i (Q.mem_side_of_vertex_eq_inl (hv i)))
  have hL_next (i : Fin 3) : L i (c (i + 1)) = 0 := (cross2AffineMap_eq_zero_iff _ _).mpr
    (Q.side_subset_range_sideGeodesic i (Q.mem_side_of_vertex_add_one_eq_inl (hv (i + 1))))
  have hL_next' : L 0 (c 1) = 0 ∧ L 1 (c 2) = 0 ∧ L 2 (c 0) = 0 :=
    ⟨by simpa using hL_next 0, by simpa using hL_next 1, by simpa using hL_next 2⟩
  have hL_opp (i : Fin 3) : 0 < L i (c (i + 2)) := (cross2AffineMap_pos_iff _ _).mpr <| by
    have hm := Q.vertex_mem_extLeftHalfPlane_sideGeodesic (i := i) (j := i + 2)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    rwa [hv (i + 2), inl_mem_extLeftHalfPlane_iff] at hm
  have haff_c : AffineIndependent ℝ c := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ c 0, Fintype.linearIndependent_iff]
    intro f hf ⟨j, hj⟩
    rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by
      decide, Finset.sum_pair (by decide)] at hf
    have hlin (i : Fin 3) : f ⟨1, by decide⟩ * (L i (c 1) - L i (c 0)) +
        f ⟨2, by decide⟩ * (L i (c 2) - L i (c 0)) = 0 := by
      have h0 := congrArg (L i).linear hf
      rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, AffineMap.linear_apply_vsub,
        AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub, map_zero] at h0
    fin_cases j
    · exact absurd rfl hj
    · have h2 := hlin 2; simp [hL_next'.2.2, hL_self 2] at h2
      exact h2.resolve_right (by simpa using hL_opp 2 : 0 < L 2 (c 1)).ne'
    · have h0 := hlin 0; simp [hL_self 0, hL_next'.1] at h0
      exact h0.resolve_right (by simpa using hL_opp 0 : 0 < L 0 (c 2)).ne'
  have hspan : affineSpan ℝ (Set.range c) = ⊤ := by
    rw [haff_c.affineSpan_eq_top_iff_card_eq_finrank_add_one, Complex.finrank_real_complex]
    norm_num
  have hbary (z : UpperHalfPlane) (hz : z ∈ Q.carrier) :
      ∃ t : Fin 3 → ℝ, (∀ j, 0 ≤ t j) ∧ (z ∈ interior Q.carrier → ∀ j, 0 < t j) ∧
        ∑ j, t j = 1 ∧ φ z = ∑ j, t j • c j := by
    have hx_nn : ∀ i : Fin 3, 0 ≤ L i (φ z) := fun i ↦
      (cross2AffineMap_nonneg_iff _ _).mpr (Q.carrier_subset_closure_leftHalfPlane i hz)
    obtain ⟨s, w, hw1, hxw⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ ℂ).mp
      (show φ z ∈ affineSpan ℝ (Set.range c) from hspan ▸ trivial)
    let t : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have ht1 : ∑ i : Fin 3, t i = 1 := by simpa [t] using hw1
    have hxt : φ z = Finset.univ.affineCombination ℝ c t := by
      rw [hxw, Finset.affineCombination_eq_linear_combination _ _ _ hw1,
        Finset.affineCombination_eq_linear_combination _ _ _ ht1]; simp [t]
    have hm (i : Fin 3) : L (i + 1) (φ z) = t i * L (i + 1) (c i) := by
      rw [hxt, Finset.map_affineCombination _ _ _ ht1 (L (i + 1)),
        Finset.affineCombination_eq_linear_combination _ _ _ ht1, Fin.sum_univ_three]
      fin_cases i <;> simp [hL_self 0, hL_self 1, hL_self 2, hL_next'.1, hL_next'.2.1,
        hL_next'.2.2, smul_eq_mul]
    have hpos (i : Fin 3) : 0 < L (i + 1) (c i) := by
      fin_cases i <;> [simpa using hL_opp 1; simpa using hL_opp 2; exact hL_opp 0]
    refine ⟨t, fun j ↦ nonneg_of_mul_nonneg_left ((hm j) ▸ hx_nn (j + 1)) (hpos j),
      fun hzi j ↦ pos_of_mul_pos_left ((hm j) ▸ (cross2AffineMap_pos_iff _ _).mpr
        ((Q.mem_interior_carrier_iff z).mp hzi (j + 1))) (hpos j).le, ht1,
      by rw [hxt, Finset.affineCombination_eq_linear_combination _ _ _ ht1]⟩
  have him_c : φ '' Q.carrier = convexHull ℝ ({c 0, c 1, c 2} : Set ℂ) := by
    apply Set.Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩; obtain ⟨t, ht0, _, ht1, hxt⟩ := hbary z hz
      exact hxt ▸ (convex_convexHull ℝ _).sum_mem (fun j _ ↦ ht0 j) ht1
        (fun j _ ↦ subset_convexHull ℝ _ (by fin_cases j <;> simp))
    · refine convexHull_min (fun x hx ↦ by
          rcases hx with rfl | rfl | rfl <;> exact ⟨v _, Q.vertex_mem_carrier (hv _), rfl⟩) ?_
      rw [show φ '' Q.carrier = Metric.ball (0 : ℂ) 1 ∩ ⋂ i : Fin 3, {x : ℂ | 0 ≤ L i x} from by
        ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨(kleinHomeomorph z).2, Set.mem_iInter.mpr fun i ↦
            (cross2AffineMap_nonneg_iff _ _).mpr (Q.carrier_subset_closure_leftHalfPlane i hz)⟩,
          fun ⟨hxB, hxL⟩ ↦ ⟨kleinHomeomorph.symm ⟨x, hxB⟩, (Q.mem_carrier_iff _).mpr fun i ↦
            (cross2AffineMap_nonneg_iff _ _).mp (by simpa [φ] using Set.mem_iInter.mp hxL i),
            by simp [φ]⟩⟩]
      exact (convex_ball _ 1).inter (convex_iInter fun i ↦ (convex_Ici 0).affine_preimage (L i))
  let E := complexToE2Rot.toLinearEquiv.toAffineEquiv
  have hfun : toE₂ = E ∘ φ := funext fun z ↦ (complexToE2Rot_kleinHomeomorph z).symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hfun, image_comp, him_c]; simpa [c, φ, E, complexToE2Rot_kleinHomeomorph] using
      E.toAffineMap.image_convexHull {c 0, c 1, c 2}
  · exact (show (fun i : Fin 3 ↦ toE₂ (v i)) = E ∘ c from
      funext fun i ↦ (complexToE2Rot_kleinHomeomorph (v i)).symm) ▸
      E.affineIndependent_iff.mpr haff_c
  · intro z hz; obtain ⟨t, _, ht_pos, ht1, hzt⟩ := hbary z (interior_subset hz)
    refine ⟨t, ht_pos hz, ht1, ?_⟩
    rw [← complexToE2Rot_kleinHomeomorph]; change complexToE2Rot (φ z) = _
    rw [hzt, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, complexToE2Rot_kleinHomeomorph]

/-! ### Section 2: `(2, 3, k)` Triangle Group Equilateral Tessellation -/

private lemma image_uhpToKlein_convexPolygon_smul_three (Q : ConvexPolygon 3)
    {v : Fin 3 → UpperHalfPlane} (hv : ∀ i, Q.vertex i = .inl (v i)) (g : PSL(2, ℝ)) :
    toE₂ '' (g • Q.carrier) =
      convexHull ℝ ({toE₂ (g • v 0), toE₂ (g • v 1), toE₂ (g • v 2)} : Set E₂) := by
  rw [← Q.carrier_smul g]
  exact (image_uhpToKlein_convexPolygon_three (g • Q) (v := fun i ↦ g • v i)
    fun i ↦ by rw [Q.vertex_smul, hv i, Sum.smul_inl]).1.1

open TauCeti.TriangleOrder in
private lemma exists_twoThreeKTriangle (k : ℕ) (hk : 7 ≤ k) : ∃ P : ConvexPolygon 3,
    P.interiorAngle 0 = π / 3 ∧ P.interiorAngle 1 = π / k ∧ P.interiorAngle 2 = π / 2 := by
  let p := elliptic 3 (by decide); let q := elliptic k (by omega)
  let r := elliptic 2 (by decide)
  have hhyp : p.IsHyperbolic q r := by
    simp only [p, q, r, isHyperbolic_iff, reciprocal_elliptic]
    have : (k : ℝ)⁻¹ ≤ (7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hk); linarith
  obtain ⟨P, hp, hq, hr, _⟩ := hhyp.exists_isCofinite_triangleGroup
  exact ⟨P, by simpa [p, angle_elliptic] using hp,
    by simpa [q, angle_elliptic] using hq, by simpa [r, angle_elliptic] using hr⟩

private def pPoly (k : ℕ) (hk : 7 ≤ k) : ConvexPolygon 3 := (exists_twoThreeKTriangle k hk).choose

private lemma pAngles (k : ℕ) (hk : 7 ≤ k) : (pPoly k hk).interiorAngle 0 = π / 3 ∧
    (pPoly k hk).interiorAngle 1 = π / k ∧ (pPoly k hk).interiorAngle 2 = π / 2 :=
  (exists_twoThreeKTriangle k hk).choose_spec

private lemma pAng0 (k : ℕ) (hk : 7 ≤ k) : (pPoly k hk).interiorAngle 0 < π / 2 := by
  rw [(pAngles k hk).1]; linarith [Real.pi_pos]

private lemma pAng1 (k : ℕ) (hk : 7 ≤ k) : (pPoly k hk).interiorAngle 1 < π / 2 := by
  rw [(pAngles k hk).2.1]
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by exact_mod_cast (by omega : 2 < k))

private lemma exists_pVert (k : ℕ) (hk : 7 ≤ k) (i : Fin 3) :
    ∃ z : UpperHalfPlane, (pPoly k hk).vertex i = .inl z := by
  rcases h : (pPoly k hk).vertex i with z | _
  · exact ⟨z, rfl⟩
  · have h0 := (pPoly k hk).interiorAngle_eq_zero_of_vertex_eq_inr h
    have ha := pAngles k hk; have hpos : (0 : ℝ) < π / k := div_pos Real.pi_pos (by positivity)
    fin_cases i <;> simp_all <;> linarith [Real.pi_pos]

private def pVert (k : ℕ) (hk : 7 ≤ k) (i : Fin 3) : UpperHalfPlane :=
  (exists_pVert k hk i).choose

private lemma pVert_spec (k : ℕ) (hk : 7 ≤ k) (i : Fin 3) :
    (pPoly k hk).vertex i = .inl (pVert k hk i) := (exists_pVert k hk i).choose_spec

private lemma pVert_inj (k : ℕ) (hk : 7 ≤ k) : Function.Injective (pVert k hk) := fun _ _ hij ↦
  (pPoly k hk).vertex_injective (by rw [pVert_spec, pVert_spec, hij])

private def pDbl (k : ℕ) (hk : 7 ≤ k) : ConvexPolygon 4 :=
  (pPoly k hk).doubleTriangle (pAng0 k hk) (pAng1 k hk)

private lemma rOrder (k : ℕ) (hk : 7 ≤ k) :
    orderOf ((pPoly k hk).vertexReflectionComp 0) = 3 ∧
      orderOf ((pPoly k hk).vertexReflectionComp 1) = k ∧
      orderOf ((pPoly k hk).vertexReflectionComp 2) = 2 :=
  let P := pPoly k hk; let ha := pAngles k hk
  ⟨P.orderOf_vertexReflectionComp_of_interiorAngle_eq (by simpa using ha.1),
   P.orderOf_vertexReflectionComp_of_interiorAngle_eq ha.2.1,
   P.orderOf_vertexReflectionComp_of_interiorAngle_eq (by simpa using ha.2.2)⟩

private lemma rPow (k : ℕ) (hk : 7 ≤ k) :
    ((pPoly k hk).vertexReflectionComp 0) ^ 3 = 1 ∧
      ((pPoly k hk).vertexReflectionComp 1) ^ k = 1 ∧
      ((pPoly k hk).vertexReflectionComp 2) ^ 2 = 1 :=
  have h := rOrder k hk
  ⟨by simpa [h.1] using pow_orderOf_eq_one ((pPoly k hk).vertexReflectionComp 0),
   by simpa [h.2.1] using pow_orderOf_eq_one ((pPoly k hk).vertexReflectionComp 1),
   by simpa [h.2.2] using pow_orderOf_eq_one ((pPoly k hk).vertexReflectionComp 2)⟩

private lemma rSmulV (k : ℕ) (hk : 7 ≤ k) (i : Fin 3) :
    (pPoly k hk).vertexReflectionComp i • pVert k hk i = pVert k hk i := by
  simpa [pVert_spec, Sum.smul_inl] using
    (show (pPoly k hk).vertexReflectionComp i • (pPoly k hk).vertex i = (pPoly k hk).vertex i by
      rw [ConvexPolygon.vertexReflectionComp_def,
        geodesicReflectionComp_smul_eq_extGeodesicReflection,
        (pPoly k hk).extGeodesicReflection_sideGeodesic_vertex_of_add_one_eq
          (i := i - 1) (j := i) (sub_add_cancel i 1),
        (pPoly k hk).extGeodesicReflection_sideGeodesic_vertex i])

private lemma pDbl_props (k : ℕ) (hk : 7 ≤ k) :
    (LocallyFinite fun γ : (pPoly k hk).triangleGroup ↦ (γ : PSL(2, ℝ)) • (pDbl k hk).carrier) ∧
      (∀ γ : (pPoly k hk).triangleGroup, γ ≠ 1 → Disjoint ((γ : PSL(2, ℝ)) •
        interior (pDbl k hk).carrier) (interior (pDbl k hk).carrier)) ∧
      (⋃ γ : (pPoly k hk).triangleGroup, (γ : PSL(2, ℝ)) • (pDbl k hk).carrier = Set.univ) := by
  let P := pPoly k hk; let h₀ := pAng0 k hk; let h₁ := pAng1 k hk; have ha := pAngles k hk
  have hcyc := P.orderOf_doubleTriangleSidePairing_cycleMap_mul_cycleAngleSum (h₀ := h₀)
    (h₁ := h₁) fun i ↦ by fin_cases i <;>
      [exact ⟨3, by simpa using ha.1⟩; exact ⟨k, ha.2.1⟩; exact ⟨2, by simpa using ha.2.2⟩]
  have hpar := P.isParabolic_doubleTriangleSidePairing_cycleMap (h₀ := h₀) (h₁ := h₁)
  have hgrp := P.triangleGroup_eq_closure_range_doubleTriangleSidePairing_map h₀ h₁
  let σ := P.doubleTriangleSidePairing h₀ h₁
  have hlf : LocallyFinite fun γ : P.triangleGroup ↦ (γ : PSL(2, ℝ)) • (pDbl k hk).carrier :=
      fun z ↦ by
    obtain ⟨U, hzU, hfin⟩ := σ.locallyFinite_smul_carrier_of_isParabolic hcyc hpar z
    let e : P.triangleGroup ≃ Subgroup.closure (Set.range σ.map) :=
      ⟨fun γ ↦ ⟨γ.1, hgrp ▸ γ.2⟩, fun γ ↦ ⟨γ.1, hgrp.symm ▸ γ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨U, hzU, (hfin.image e.symm).subset fun γ hγ ↦ ⟨e γ, hγ, rfl⟩⟩
  refine ⟨hlf, fun γ hγ ↦ σ.disjoint_smul_interior_carrier_of_isParabolic hcyc hpar
      ⟨γ.1, hgrp ▸ γ.2⟩ (fun h ↦ hγ (OneMemClass.coe_eq_one.mp (congrArg Subtype.val h))),
    σ.iUnion_smul_carrier_eq_univ P.doubleTriangleSidePairing_map_mem_triangleGroup hlf⟩

private lemma r0Z1_ne (k : ℕ) (hk : 7 ≤ k) :
    let r₀ := (pPoly k hk).vertexReflectionComp 0; let z₁ := pVert k hk 1
    r₀ • z₁ ≠ z₁ ∧ (r₀ ^ 2) • z₁ ≠ z₁ ∧ r₀ • z₁ ≠ (r₀ ^ 2) • z₁ := by
  intro r₀ z₁; let P := pPoly k hk
  have hne : r₀ • z₁ ≠ z₁ := by
    intro hfix
    have hg0 : geodesicReflection (P.sideGeodesic 0) z₁ = z₁ := by
      have h0 := P.extGeodesicReflection_sideGeodesic_vertex_of_add_one_eq (i := 0) (j := 1) rfl
      rwa [pVert_spec, extGeodesicReflection_inl, Sum.inl.injEq] at h0
    have hg2 : geodesicReflection (P.sideGeodesic 2) z₁ = z₁ := by
      have hs := congrArg (geodesicReflection (P.sideGeodesic 0)) hfix
      dsimp only [r₀, P] at hs; rwa [(pPoly k hk).vertexReflectionComp_zero,
        geodesicReflectionComp_smul, geodesicReflection_geodesicReflection, hg0] at hs
    rw [geodesicReflection_apply_eq_self_iff] at hg2
    have hside : z₁ ∈ P.side 2 := (P.carrier_inter_range_sideGeodesic 2).symm ▸
      ⟨P.vertex_mem_carrier (pVert_spec k hk 1), hg2⟩
    exact absurd (P.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side (pVert_spec k hk 1) hside)
      (by decide)
  have hr03 : r₀ ^ 3 = 1 := (rPow k hk).1; refine ⟨hne, fun hfix ↦ hne ?_, fun h ↦ hne ?_⟩
  · rw [← hfix, ← mul_smul, ← pow_succ', hr03, one_smul]; exact hfix.symm
  · have h' := congrArg (r₀⁻¹ • ·) h; rw [← mul_smul, inv_mul_cancel, one_smul, sq, ← mul_smul,
      ← mul_assoc, inv_mul_cancel, one_mul] at h'; exact h'.symm

private lemma r21Rel (k : ℕ) (hk : 7 ≤ k) :
    let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
    let r₁ := P.vertexReflectionComp 1; let r₂ := P.vertexReflectionComp 2
    let z₁ := pVert k hk 1; let z₂ := pVert k hk 2
    r₂ • z₁ = (r₀ ^ 2) • z₁ ∧ r₂ • ((r₀ ^ 2) • z₁) = z₁ ∧ r₁ • (r₀ • z₁) = (r₀ ^ 2) • z₁ ∧
      r₀ • z₂ = geodesicReflection (P.sideGeodesic 0) z₂ := by
  intro P r₀ r₁ r₂ z₁ z₂; have hr03 := (rPow k hk).1; have hr22 := (rPow k hk).2.2
  have hrel : r₂ * r₁ * r₀ = 1 := P.vertexReflectionComp_two_mul_one_mul_zero
  have hr2r1 : r₂ * r₁ = r₀ ^ 2 := by
    rw [← one_mul (r₀ ^ 2), ← hrel, mul_assoc (r₂ * r₁) r₀ (r₀ ^ 2), ← pow_succ', hr03, mul_one]
  have hr2z1 : r₂ • z₁ = (r₀ ^ 2) • z₁ :=
    (congrArg (r₂ • ·) (rSmulV k hk 1).symm).trans (by rw [← mul_smul, hr2r1])
  have hr1r0 : r₁ * r₀ * r₁ = r₀ ^ 2 := by
    have hsq : (r₁ * r₀) ^ 2 = 1 := by
      rw [← inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hrel) :
        r₂ = (r₁ * r₀)⁻¹), inv_pow, hr22, inv_one]
    rw [show r₁ * r₀ * r₁ = (r₁ * r₀) ^ 2 * r₀⁻¹ by
        rw [sq, mul_assoc (r₁ * r₀), mul_assoc r₁ r₀ r₀⁻¹, mul_inv_cancel, mul_one],
      hsq, one_mul, ← eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hr03])]
  refine ⟨hr2z1, by rw [← hr2z1, ← mul_smul, ← sq, hr22, one_smul],
    (congrArg (fun x ↦ r₁ • (r₀ • x)) (rSmulV k hk 1).symm).trans
      (by rw [← mul_smul, ← mul_smul, hr1r0]), ?_⟩
  have h2 := P.extGeodesicReflection_sideGeodesic_vertex 2
  rw [pVert_spec, extGeodesicReflection_inl, Sum.inl.injEq] at h2
  dsimp only [r₀]; rw [P.vertexReflectionComp_zero, geodesicReflectionComp_smul, h2]

private lemma r0Pow {k : ℕ} (hk : 7 ≤ k) :
    let r₀ := (pPoly k hk).vertexReflectionComp 0
    r₀ * r₀ ^ 2 = 1 ∧ r₀ ^ 2 * r₀ = 1 ∧ r₀⁻¹ = r₀ ^ 2 ∧ (r₀ ^ 2)⁻¹ = r₀ ∧ (r₀ ^ 2) ^ 2 = r₀ := by
  intro r₀; have h := (rPow k hk).1
  have h12 : r₀ * r₀ ^ 2 = 1 := by rw [← pow_succ', h]
  have h21 : r₀ ^ 2 * r₀ = 1 := by rw [← pow_succ, h]
  exact ⟨h12, h21, (eq_inv_of_mul_eq_one_left h21).symm, (eq_inv_of_mul_eq_one_left h12).symm,
    by rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by norm_num, pow_add, pow_one, h, one_mul]⟩

private lemma r0Z1 {k : ℕ} (hk : 7 ≤ k) :
    let r₀ := (pPoly k hk).vertexReflectionComp 0; let z₁ := pVert k hk 1
    r₀ • ((r₀ ^ 2) • z₁) = z₁ ∧ (r₀ ^ 2) • (r₀ • z₁) = z₁ ∧
      r₀ • (r₀ • z₁) = (r₀ ^ 2) • z₁ ∧ (r₀ ^ 2) • ((r₀ ^ 2) • z₁) = r₀ • z₁ := by
  intro r₀ z₁; have h := r0Pow hk
  exact ⟨by rw [← mul_smul, h.1, one_smul], by rw [← mul_smul, h.2.1, one_smul],
    by rw [← mul_smul, sq], by rw [← mul_smul, ← sq, h.2.2.2.2]⟩

private lemma z2Seg (k : ℕ) (hk : 7 ≤ k) :
    let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
    let z₁ := pVert k hk 1; let z₂ := pVert k hk 2
    z₂ ∈ UpperHalfPlane.geodesicSegment z₁ ((r₀ ^ 2) • z₁) ∧
      geodesicBetween z₁ ((r₀ ^ 2) • z₁) = geodesicBetween z₁ z₂ := by
  intro P r₀ z₁ z₂; let r₂ := P.vertexReflectionComp 2; have hr22 := (rPow k hk).2.2
  have h12 : z₁ ≠ z₂ := (pVert_inj k hk).ne (by decide)
  have hne : (r₀ ^ 2) • z₁ ≠ z₁ := (r0Z1_ne k hk).2.1
  have hrel := r21Rel k hk; have hr2z1 := hrel.1; have hr2z2 : r₂ • z₂ = z₂ := rSmulV k hk 2
  have h12_img : z₂ ≠ r₂ • z₁ := fun h ↦ h12.symm <| by
    have h' := congrArg (r₂ • ·) h; rwa [hr2z2, ← mul_smul, ← sq, hr22, one_smul] at h'
  have h2θ : 2 • z₂.orientedAngle z₁ (r₂ • z₁) = 0 := by
    have hsm := orientedAngle_smul r₂ h12.symm h12_img
    rw [hr2z2, hrel.1, hrel.2.1, ← hr2z1] at hsm
    have hadd := UpperHalfPlane.orientedAngle_add z₂ z₁ (r₂ • z₁) z₁
    rwa [hsm, UpperHalfPlane.orientedAngle_self, ← two_nsmul] at hadd
  have hdeq : dist z₂ (r₂ • z₁) = dist z₂ z₁ := by
    conv_lhs => rw [← hr2z2]; exact dist_smul r₂ z₂ z₁
  have htheta_pi : z₂.orientedAngle z₁ (r₂ • z₁) = Real.pi := by
    refine (Real.Angle.two_nsmul_eq_zero_iff.mp h2θ).resolve_left fun h0 ↦ ?_
    have hpa : BirkhoffGeometry.poincarePlaneAngle z₁ z₂ (r₂ • z₁) = 0 := by
      rw [BirkhoffGeometry.poincarePlaneAngle_apply,
        UpperHalfPlane.interiorAngle_eq_abs_toReal_orientedAngle, h0]; simp
    rw [BirkhoffGeometry.poincarePlaneAngle_eq_hyperboloidPlaneAngle h12.symm h12_img,
      BirkhoffGeometry.hyperboloidPlaneAngle_apply] at hpa
    have hdist := (TauCeti.Hyperboloid.hyperboloidAngle_eq_zero_iff
      (BirkhoffGeometry.upperHalfPlaneToHyperboloid.injective.ne h12)
      (BirkhoffGeometry.upperHalfPlaneToHyperboloid.injective.ne h12_img.symm)).mp hpa
    simp only [BirkhoffGeometry.hyperboloidDist_upperHalfPlaneToHyperboloid] at hdist
    rw [hdeq, sub_self, abs_zero] at hdist; exact hne (hr2z1 ▸ (dist_eq_zero.mp hdist).symm)
  obtain ⟨t, ht⟩ := (orientedAngle_sign_eq_zero_iff h12_img).mp
    (by rw [htheta_pi, Real.Angle.sign_coe_pi])
  have hdt : |t| = dist z₁ z₂ := by
    rw [show |t| = dist (geodesicLine (geodesicBetween z₂ z₁) 0)
        (geodesicLine (geodesicBetween z₂ z₁) t) by rw [dist_geodesicLine, zero_sub, abs_neg],
      geodesicLine_geodesicBetween_zero, ht, hdeq, dist_comm]
  have ht_neg : t = -dist z₁ z₂ := (abs_eq (dist_nonneg : 0 ≤ dist z₁ z₂) |>.mp hdt).resolve_left
    fun hpos ↦ hne (hr2z1 ▸ by rw [← ht, hpos, dist_comm, geodesicLine_geodesicBetween_dist])
  have hline_end : geodesicLine (geodesicBetween z₁ z₂) (2 * dist z₁ z₂) = r₂ • z₁ := by
    rw [← ht, ht_neg, geodesicBetween_swap h12, geodesicLine_mul_pslS, geodesicLine_mul_dilation]
    congr 1; ring
  have hdist_full : dist z₁ (r₂ • z₁) = 2 * dist z₁ z₂ := by
    conv_lhs => rw [← hline_end]; arg 1; rw [← geodesicLine_geodesicBetween_zero z₁ z₂]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two dist_nonneg)]
  have hbet : geodesicBetween z₁ z₂ = geodesicBetween z₁ (r₂ • z₁) :=
    eq_geodesicBetween_of_geodesicLine_eq (hr2z1 ▸ hne.symm)
      (geodesicLine_geodesicBetween_zero z₁ z₂) (by rw [hdist_full, hline_end])
  refine ⟨(UpperHalfPlane.mem_geodesicSegment_iff _ _ _).mpr ⟨dist z₁ z₂,
    ⟨dist_nonneg, by rw [← hr2z1, hdist_full]; linarith [dist_nonneg (x := z₁) (y := z₂)]⟩,
    by rw [← hr2z1, ← hbet]; exact geodesicLine_geodesicBetween_dist z₁ z₂⟩,
    by rw [← hr2z1, ← hbet]⟩

private lemma r0Z2_ne (k : ℕ) (hk : 7 ≤ k) :
    let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
    let z₁ := pVert k hk 1; let z₂ := pVert k hk 2
    r₀ • z₂ ∈ leftHalfPlane (P.sideGeodesic 1) ∧ r₀ • z₂ ≠ z₁ := by
  intro P r₀ z₁ z₂; let D := pDbl k hk
  have h0 := P.doubleTriangle_vertex (h₀ := pAng0 k hk) (h₁ := pAng1 k hk)
  have hD1 : D.vertex 1 = .inl (r₀ • z₂) := by
    have h1 := congrFun h0 1; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rwa [pVert_spec k hk 2, extGeodesicReflection_inl, ← (r21Rel k hk).2.2.2] at h1
  have hD_side2 : D.sideGeodesic 2 = P.sideGeodesic 1 := by
    change (P.doubleTriangle (pAng0 k hk) (pAng1 k hk)).sideGeodesic 2 = P.sideGeodesic 1
    rw [ConvexPolygon.sideGeodesic_def, ConvexPolygon.sideGeodesic_def, h0]; rfl
  have hrz2_left : r₀ • z₂ ∈ leftHalfPlane (P.sideGeodesic 1) := by
    have hm := D.vertex_mem_extLeftHalfPlane_sideGeodesic (i := 2) (j := 1)
      (by decide) (by decide)
    rwa [hD_side2, hD1, inl_mem_extLeftHalfPlane_iff] at hm
  refine ⟨hrz2_left, fun h ↦ ?_⟩; change r₀ • z₂ = z₁ at h
  exact (disjoint_leftHalfPlane_range_geodesicLine (P.sideGeodesic 1)).le_bot
    ⟨by change z₁ ∈ _; rwa [← h], P.side_subset_range_sideGeodesic 1
      (P.mem_side_of_vertex_eq_inl (pVert_spec k hk 1))⟩

private def tVert (k : ℕ) (hk : 7 ≤ k) : Fin 3 → UpperHalfPlane :=
  let r₀ := (pPoly k hk).vertexReflectionComp 0
  ![pVert k hk 1, (r₀ ^ 2) • pVert k hk 1, r₀ • pVert k hk 1]

private lemma tVert_inj (k : ℕ) (hk : 7 ≤ k) : Function.Injective (tVert k hk) := by
  have hne := r0Z1_ne k hk; intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [tVert, hne.1, hne.1.symm, hne.2.1, hne.2.1.symm, hne.2.2, hne.2.2.symm]

private def tPoly (k : ℕ) (hk : 7 ≤ k) : ConvexPolygon 3 :=
  let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0; let z₁ := pVert k hk 1
  let v := tVert k hk; have hr0 := r0Z1 hk
  have hv_ne : ∀ i : Fin 3, v i ≠ v (i + 1) :=
    fun i ↦ (tVert_inj k hk).ne (by fin_cases i <;> decide)
  have hr0_z1_mem : r₀ • z₁ ∈ leftHalfPlane (geodesicBetween z₁ ((r₀ ^ 2) • z₁)) := by
    rw [show leftHalfPlane (geodesicBetween z₁ ((r₀ ^ 2) • z₁)) =
        leftHalfPlane (P.sideGeodesic 1) by
      rw [(z2Seg k hk).2, P.sideGeodesic_def 1, show (1 + 1 : Fin 3) = 2 by decide, pVert_spec,
        pVert_spec, leftHalfPlane_geodesicFromTo_inl_inl ((pVert_inj k hk).ne (by decide))]]
    have hrz2 := r0Z2_ne k hk; let φ : UpperHalfPlane → ℂ := fun z ↦ (kleinHomeomorph z : ℂ)
    have hseg_r0 : r₀ • pVert k hk 2 ∈ UpperHalfPlane.geodesicSegment z₁ (r₀ • z₁) := by
      have hs := Set.smul_mem_smul_set (a := r₀) (z2Seg k hk).1
      rwa [smul_geodesicSegment, hr0.1, UpperHalfPlane.geodesicSegment_comm] at hs
    have hseg_c : φ (r₀ • pVert k hk 2) ∈ segment ℝ (φ z₁) (φ (r₀ • z₁)) :=
      image_kleinHomeomorph_geodesicSegment z₁ (r₀ • z₁) ▸ ⟨_, hseg_r0, rfl⟩
    rw [segment_eq_image] at hseg_c; obtain ⟨t, ⟨ht0, _⟩, htc⟩ := hseg_c
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by
      subst h; exact hrz2.2 (kleinHomeomorph.injective
        (Subtype.ext (by simpa [φ, P, r₀] using htc.symm)))
    let L := cross2AffineMap (P.sideGeodesic 1)
    have L_z1 : L (φ z₁) = 0 := (cross2AffineMap_eq_zero_iff _ _).mpr
      (P.side_subset_range_sideGeodesic 1 (P.mem_side_of_vertex_eq_inl (pVert_spec k hk 1)))
    have haff : L (φ (r₀ • pVert k hk 2)) = (1 - t) * L (φ z₁) + t * L (φ (r₀ • z₁)) := by
      dsimp only at htc; rw [← htc, ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    rw [L_z1, mul_zero, zero_add] at haff
    exact (cross2AffineMap_pos_iff (P.sideGeodesic 1) (r₀ • z₁)).mp
      (pos_of_mul_pos_right (haff ▸ (cross2AffineMap_pos_iff _ _).mpr hrz2.1) ht_pos.le)
  have hrot : ∀ i : Fin 3, v (i + 2) ∈ leftHalfPlane (geodesicBetween (v i) (v (i + 1))) := by
    have hsm (g : PSL(2, ℝ)) : g • (r₀ • z₁) ∈
        leftHalfPlane (geodesicBetween (g • z₁) (g • ((r₀ ^ 2) • z₁))) := by
      have hs := Set.smul_mem_smul_set (a := g) hr0_z1_mem
      rwa [smul_leftHalfPlane, ← geodesicBetween_smul _ (r0Z1_ne k hk).2.1.symm] at hs
    intro i; dsimp only at hr0
    fin_cases i <;> [exact hr0_z1_mem; (have h := hsm (r₀ ^ 2); rwa [hr0.2.1, hr0.2.2.2] at h);
      (have h := hsm r₀; rwa [hr0.2.2.1, hr0.1] at h)]
  { vertex := fun i ↦ .inl (v i), three_le := le_rfl
    vertex_ne_vertex_add_one := fun i h ↦ hv_ne i (Sum.inl.inj h)
    vertex_mem_extLeftHalfPlane := fun i j hji hji1 ↦ by
      have hj : j = i + 2 := by fin_cases i <;> fin_cases j <;> simp_all
      subst hj; exact inl_mem_extLeftHalfPlane_iff.mpr <| by
        rw [leftHalfPlane_geodesicFromTo_inl_inl (hv_ne i)]; exact hrot i }

private def rPoly (k : ℕ) (hk : 7 ≤ k) : ConvexPolygon 3 :=
  let P := pPoly k hk; let g₀ := P.sideGeodesic 0
  { vertex := fun i ↦ extGeodesicReflection g₀ (P.vertex (-i)), three_le := le_rfl
    vertex_ne_vertex_add_one := fun i ↦ (extGeodesicReflection_injective g₀).ne
      (by rw [← show -(i + 1) + 1 = -i by abel]; exact (P.vertex_ne_vertex_add_one _).symm)
    vertex_mem_extLeftHalfPlane := fun i j hji hji1 ↦ by
      have hj : j = i + 2 := by fin_cases i <;> fin_cases j <;> simp_all
      subst hj; rw [← show -(i + 1) + 1 = -i by abel]
      refine (extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff g₀
        (P.vertex_ne_vertex_add_one _) (P.vertex (-(i + 2)))).mpr ?_
      rw [← P.sideGeodesic_def, show -(i + 2) = -(i + 1) - 1 by abel]
      exact P.vertex_mem_extLeftHalfPlane_sideGeodesic
        (by fin_cases i <;> decide) (by fin_cases i <;> decide) }

private lemma rPoly_carrier (k : ℕ) (hk : 7 ≤ k) :
    let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
    let z₀ := pVert k hk 0; let z₁ := pVert k hk 1; let z₂ := pVert k hk 2
    (∀ i, (rPoly k hk).vertex i = .inl ((![z₀, r₀ • z₂, z₁] : Fin 3 → UpperHalfPlane) i)) ∧
      (rPoly k hk).carrier = geodesicReflection (P.sideGeodesic 0) '' P.carrier := by
  intro P r₀ z₀ z₁ z₂; let g₀ := P.sideGeodesic 0; refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp only [rPoly]
    · exact (P.extGeodesicReflection_sideGeodesic_vertex 0).trans (pVert_spec k hk 0)
    · change extGeodesicReflection g₀ (P.vertex 2) = .inl (r₀ • z₂)
      rw [pVert_spec, extGeodesicReflection_inl, (r21Rel k hk).2.2.2]
    · exact (P.extGeodesicReflection_sideGeodesic_vertex_of_add_one_eq
        (i := 0) (j := 1) rfl).trans (pVert_spec k hk 1)
  · suffices hiff : ∀ x, geodesicReflection g₀ x ∈ (rPoly k hk).carrier ↔ x ∈ P.carrier by
      ext y; have h := hiff (geodesicReflection g₀ y)
      rw [geodesicReflection_geodesicReflection] at h
      exact h.trans ⟨fun hy ↦ ⟨_, hy, geodesicReflection_geodesicReflection g₀ y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, geodesicReflection_geodesicReflection]⟩
    intro x; simp only [ConvexPolygon.mem_carrier_iff]
    have hside (i : Fin 3) : geodesicReflection g₀ x ∈
          closure (leftHalfPlane ((rPoly k hk).sideGeodesic i)) ↔
          x ∈ closure (leftHalfPlane (P.sideGeodesic (2 - i))) := by
      rw [ConvexPolygon.sideGeodesic_def, P.sideGeodesic_def]
      change geodesicReflection g₀ x ∈ closure (leftHalfPlane (geodesicFromTo
        (extGeodesicReflection g₀ (P.vertex (-i)))
        (extGeodesicReflection g₀ (P.vertex (-(i + 1)))))) ↔ _
      rw [show (-(i + 1) : Fin 3) = 2 - i by fin_cases i <;> decide,
        show (-i : Fin 3) = (2 - i) + 1 by fin_cases i <;> decide]
      exact geodesicReflection_mem_closure_leftHalfPlane_geodesicFromTo_iff
        g₀ (P.vertex_ne_vertex_add_one (2 - i)) x
    exact ⟨fun h i ↦ by simpa [show (2 : Fin 3) - (2 - i) = i by fin_cases i <;> decide] using
        (hside (2 - i)).mp (h (2 - i)), fun h i ↦ (hside i).mpr (h (2 - i))⟩

private lemma combo3_mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V] {p q r : V}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p, q, r} : Set V) := by
  simpa [Fin.sum_univ_three, add_assoc] using (convex_convexHull ℝ ({p, q, r} : Set V)).sum_mem
    (t := Finset.univ) (w := ![a, b, c]) (z := ![p, q, r])
    (fun i _ ↦ by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three, add_assoc] using h1)
    (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))

private lemma convexHull_triple_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (p q r : V) :
    convexHull ℝ ({p, q, r} : Set V) = {x : V | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a + b + c = 1 ∧ x = a • p + b • q + c • r} := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) (fun _ ⟨_, _, _, ha, hb, hc, h1, hx⟩ ↦
    hx ▸ combo3_mem_hull ha hb hc h1)
  · rintro x (rfl | rfl | rfl) <;> [exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
      by simp⟩; exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩;
      exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩]
  · rintro _ ⟨a₁, b₁, c₁, _, _, _, h1, rfl⟩ _ ⟨a₂, b₂, c₂, _, _, _, h2, rfl⟩ s t _ _ hst
    exact ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, s * c₁ + t * c₂, by positivity, by positivity,
      by positivity, by linear_combination s * h1 + t * h2 + hst, by module⟩

private lemma split_triangle_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    {w₀ w₁ w₂ u₀ : V} {c₀ c₁ c₂ a₀ a₁ a₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc1 : c₀ + c₁ + c₂ = 1) (ha₂ : 0 ≤ a₂) (ha1 : a₀ + a₁ + a₂ = 1)
    (hu₀ : u₀ = c₀ • w₀ + c₁ • w₁ + c₂ • w₂) (h0 : a₂ / c₂ ≤ a₀ / c₀) (h1 : a₂ / c₂ ≤ a₁ / c₁) :
    a₀ • w₀ + a₁ • w₁ + a₂ • w₂ ∈ convexHull ℝ ({u₀, w₀, w₁} : Set V) := by
  let r := a₂ / c₂; have hr2 : r * c₂ = a₂ := div_mul_cancel₀ a₂ hc₂.ne'
  rw [show a₀ • w₀ + a₁ • w₁ + a₂ • w₂ = r • u₀ + (a₀ - r * c₀) • w₀ + (a₁ - r * c₁) • w₁ by
    rw [hu₀, ← hr2]; module]
  exact combo3_mem_hull (div_nonneg ha₂ hc₂.le) (sub_nonneg.mpr ((le_div_iff₀ hc₀).mp h0))
    (sub_nonneg.mpr ((le_div_iff₀ hc₁).mp h1)) (by linear_combination -r * hc1 + ha1 + hr2)

private lemma split_triangle_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    {w₀ w₁ w₂ u₀ x : V} {c : Fin 3 → ℝ} (hc_pos : ∀ j, 0 < c j) (hc1 : ∑ j, c j = 1)
    (hu₀ : u₀ = c 0 • w₀ + c 1 • w₁ + c 2 • w₂) (hx : x ∈ convexHull ℝ ({w₀, w₁, w₂} : Set V)) :
    x ∈ convexHull ℝ ({u₀, w₀, w₁} : Set V) ∨ x ∈ convexHull ℝ ({u₀, w₁, w₂} : Set V) ∨
      x ∈ convexHull ℝ ({u₀, w₂, w₀} : Set V) := by
  rw [convexHull_triple_eq] at hx; obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩ := hx
  have hc_sum : c 0 + c 1 + c 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hc1
  let r₀ := a₀ / c 0; let r₁ := a₁ / c 1; let r₂ := a₂ / c 2
  rcases le_total r₂ (min r₀ r₁) with h2 | h01
  · exact Or.inl (split_triangle_step (hc_pos 0) (hc_pos 1) (hc_pos 2) hc_sum ha₂ ha_sum hu₀
      (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _)))
  · rcases le_total r₀ r₁ with h0 | h1
    · exact (show a₀ • w₀ + a₁ • w₁ + a₂ • w₂ = a₁ • w₁ + a₂ • w₂ + a₀ • w₀ by module) ▸
        Or.inr (Or.inl (split_triangle_step (hc_pos 1) (hc_pos 2) (hc_pos 0) (by linarith) ha₀
          (by linarith) (by rw [hu₀]; module) h0 ((le_of_eq (min_eq_left h0).symm).trans h01)))
    · exact (show a₀ • w₀ + a₁ • w₁ + a₂ • w₂ = a₂ • w₂ + a₀ • w₀ + a₁ • w₁ by module) ▸
        Or.inr (Or.inr (split_triangle_step (hc_pos 2) (hc_pos 0) (hc_pos 1) (by linarith) ha₁
          (by linarith) (by rw [hu₀]; module) ((le_of_eq (min_eq_right h1).symm).trans h01) h1))

private lemma split_triangle_edge {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u a b m x : V} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hm : m = (1 - s) • a + s • b)
    (hx : x ∈ convexHull ℝ ({u, a, b} : Set V)) :
    x ∈ convexHull ℝ ({u, a, m} : Set V) ∨ x ∈ convexHull ℝ ({u, m, b} : Set V) := by
  rw [convexHull_triple_eq] at hx; obtain ⟨t, α, β, ht, hα, hβ, hsum, rfl⟩ := hx
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1; rcases le_total (β / s) (α / (1 - s)) with h | h
  · left; let r := β / s; have hrs : r * s = β := div_mul_cancel₀ β hs0.ne'
    exact (show t • u + α • a + β • b = t • u + (α - r * (1 - s)) • a + r • m by
      rw [hm, ← hrs]; module) ▸ combo3_mem_hull ht (sub_nonneg.mpr ((le_div_iff₀ hs1').mp h))
        (div_nonneg hβ hs0.le) (by linear_combination hsum + hrs)
  · right; let r := α / (1 - s); have hr1 : r * (1 - s) = α := div_mul_cancel₀ α hs1'.ne'
    exact (show t • u + α • a + β • b = t • u + r • m + (β - r * s) • b by
      rw [hm, ← hr1]; module) ▸ combo3_mem_hull ht (div_nonneg hα hs1'.le)
        (sub_nonneg.mpr ((le_div_iff₀ hs0).mp h)) (by linear_combination hsum + hr1)

private lemma z0_int (k : ℕ) (hk : 7 ≤ k) : pVert k hk 0 ∈ interior (tPoly k hk).carrier := by
  let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
  let z₀ := pVert k hk 0; let tilePoly := tPoly k hk
  have hr0 := r0Z1 hk; have hr₀_z0 : r₀ • z₀ = z₀ := rSmulV k hk 0
  have hz₀_0 : z₀ ∈ leftHalfPlane (tilePoly.sideGeodesic 0) := by
    have hside0 : leftHalfPlane (tilePoly.sideGeodesic 0) = leftHalfPlane (P.sideGeodesic 1) := by
      rw [ConvexPolygon.sideGeodesic_def]; dsimp only [tilePoly, tPoly, tVert]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (0 + 1 : Fin 3) = 1 by decide]
      rw [leftHalfPlane_geodesicFromTo_inl_inl (r0Z1_ne k hk).2.1.symm, (z2Seg k hk).2,
        P.sideGeodesic_def 1, show (1 + 1 : Fin 3) = 2 by decide, pVert_spec, pVert_spec,
        leftHalfPlane_geodesicFromTo_inl_inl ((pVert_inj k hk).ne (by decide))]
    have hm := P.vertex_mem_extLeftHalfPlane_sideGeodesic (i := 1) (j := 0)
      (by decide) (by decide)
    rw [pVert_spec, inl_mem_extLeftHalfPlane_iff] at hm; exact hside0 ▸ hm
  have hsm (g : PSL(2, ℝ)) (j : Fin 3) (hj : g • tilePoly.vertex 0 = tilePoly.vertex j ∧
      g • tilePoly.vertex 1 = tilePoly.vertex (j + 1)) (hgz : g • z₀ = z₀) :
      z₀ ∈ leftHalfPlane (tilePoly.sideGeodesic j) := by
    rw [← show g • leftHalfPlane (tilePoly.sideGeodesic 0) =
        leftHalfPlane (tilePoly.sideGeodesic j) by
      rw [ConvexPolygon.sideGeodesic_def, ConvexPolygon.sideGeodesic_def,
        ← leftHalfPlane_geodesicFromTo_smul g (tilePoly.vertex_ne_vertex_add_one 0),
        show (0 + 1 : Fin 3) = 1 by decide, hj.1, hj.2]]
    exact hgz ▸ Set.smul_mem_smul_set hz₀_0
  rw [ConvexPolygon.mem_interior_carrier_iff]; intro i; fin_cases i <;> [exact hz₀_0;
    exact hsm (r₀ ^ 2) 1 ⟨rfl, congrArg Sum.inl hr0.2.2.2⟩ (by rw [sq, mul_smul, hr₀_z0, hr₀_z0]);
    exact hsm r₀ 2 ⟨rfl, congrArg Sum.inl hr0.1⟩ hr₀_z0]

private lemma tile_eq_tPoly (k : ℕ) (hk : 7 ≤ k) :
    let r₀ := (pPoly k hk).vertexReflectionComp 0; let D := pDbl k hk
    D.carrier ∪ r₀ • D.carrier ∪ (r₀ ^ 2) • D.carrier = (tPoly k hk).carrier := by
  intro r₀ D; let P := pPoly k hk; let r₂ := P.vertexReflectionComp 2
  let z₀ := pVert k hk 0; let z₁ := pVert k hk 1; let z₂ := pVert k hk 2
  let Q' := rPoly k hk; let tilePoly := tPoly k hk
  obtain ⟨⟨htile_im, _⟩, htile_int⟩ :=
    image_uhpToKlein_convexPolygon_three tilePoly (v := tVert k hk) fun _ ↦ rfl
  have htile_im' : toE₂ '' tilePoly.carrier =
      convexHull ℝ ({toE₂ z₁, toE₂ ((r₀ ^ 2) • z₁), toE₂ (r₀ • z₁)} : Set E₂) := by
    simpa [tVert] using htile_im
  have hQ' := rPoly_carrier k hk; have hD_eq : D.carrier = P.carrier ∪ Q'.carrier := by
    rw [show D = P.doubleTriangle (pAng0 k hk) (pAng1 k hk) from rfl,
      ConvexPolygon.carrier_doubleTriangle, hQ'.2]
  have hr0 := r0Z1 hk; have hr03 := (rPow k hk).1; have hr0_z0 : r₀ • z₀ = z₀ := rSmulV k hk 0
  have hr02_z0 : (r₀ ^ 2) • z₀ = z₀ := by rw [sq, mul_smul, hr0_z0, hr0_z0]
  have hP_im (g : PSL(2, ℝ)) : toE₂ '' (g • P.carrier) =
      convexHull ℝ ({toE₂ (g • z₀), toE₂ (g • z₁), toE₂ (g • z₂)} : Set E₂) :=
    image_uhpToKlein_convexPolygon_smul_three P (pVert_spec k hk) g
  have hQ'_im (g : PSL(2, ℝ)) : toE₂ '' (g • Q'.carrier) =
      convexHull ℝ ({toE₂ (g • z₀), toE₂ (g • (r₀ • z₂)), toE₂ (g • z₁)} : Set E₂) :=
    image_uhpToKlein_convexPolygon_smul_three Q' hQ'.1 g
  let w₀ := toE₂ z₁; let w₁ := toE₂ ((r₀ ^ 2) • z₁); let w₂ := toE₂ (r₀ • z₁)
  let m₀ := toE₂ z₂; let m₁ := toE₂ ((r₀ ^ 2) • z₂); let m₂ := toE₂ (r₀ • z₂)
  have hz2_ne1 : z₂ ≠ z₁ := (pVert_inj k hk).ne (by decide)
  have hz2_ne2 : z₂ ≠ (r₀ ^ 2) • z₁ := fun h ↦ hz2_ne1 <| by
    rw [← (r21Rel k hk).1] at h; have h' := congrArg (r₂ • ·) h
    rwa [rSmulV k hk 2, ← mul_smul, ← sq, (rPow k hk).2.2, one_smul] at h'
  have hseg_pt (g : PSL(2, ℝ)) (a b : UpperHalfPlane) (ha : g • z₁ = a)
      (hb : g • ((r₀ ^ 2) • z₁) = b) :
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ toE₂ (g • z₂) = (1 - s) • toE₂ a + s • toE₂ b := by
    have hsm : g • z₂ ∈ UpperHalfPlane.geodesicSegment a b := by
      simpa only [← ha, ← hb, smul_geodesicSegment] using
        Set.smul_mem_smul_set (a := g) (z2Seg k hk).1
    have hmc : toE₂ (g • z₂) ∈ segment ℝ (toE₂ a) (toE₂ b) :=
      image_uhpToKlein_geodesicSegment a b ▸ ⟨g • z₂, hsm, rfl⟩
    rw [segment_eq_image] at hmc; obtain ⟨s, ⟨hs0, hs1⟩, hms⟩ := hmc
    refine ⟨s, lt_of_le_of_ne hs0 ?_, lt_of_le_of_ne hs1 ?_,
      by simpa [smul_eq_mul] using hms.symm⟩
    · rintro rfl; exact hz2_ne1
        ((MulAction.injective g) ((toE₂_inj (by simpa using hms.symm)).trans ha.symm))
    · rintro rfl; exact hz2_ne2
        ((MulAction.injective g) ((toE₂_inj (by simpa using hms.symm)).trans hb.symm))
  obtain ⟨s₀, hs0_pos, hs0_lt, hm0_eq⟩ :=
    hseg_pt 1 z₁ ((r₀ ^ 2) • z₁) (one_smul _ _) (one_smul _ _); rw [one_smul] at hm0_eq
  obtain ⟨s₁, hs1_pos, hs1_lt, hm1_eq⟩ := hseg_pt (r₀ ^ 2) ((r₀ ^ 2) • z₁) (r₀ • z₁) rfl hr0.2.2.2
  obtain ⟨s₂, hs2_pos, hs2_lt, hm2_eq⟩ := hseg_pt r₀ (r₀ • z₁) z₁ rfl hr0.1
  obtain ⟨c, hc_pos, hc1, hu₀⟩ := htile_int z₀ (z0_int k hk)
  have hu₀' : toE₂ z₀ = c 0 • w₀ + c 1 • w₁ + c 2 • w₂ := by
    simpa [w₀, w₁, w₂, tVert, Fin.sum_univ_three, add_assoc] using hu₀
  let H := convexHull ℝ ({w₀, w₁, w₂} : Set E₂)
  let ch (a b c : E₂) := convexHull ℝ ({a, b, c} : Set E₂)
  have hT₀_im : toE₂ '' (D.carrier ∪ r₀ • D.carrier ∪ (r₀ ^ 2) • D.carrier) = H := by
    have hu_union : toE₂ '' (D.carrier ∪ r₀ • D.carrier ∪ (r₀ ^ 2) • D.carrier) =
        ch (toE₂ z₀) w₀ m₀ ∪ ch (toE₂ z₀) m₂ w₀ ∪ ch (toE₂ z₀) w₂ m₂ ∪
          ch (toE₂ z₀) m₁ w₂ ∪ ch (toE₂ z₀) w₁ m₁ ∪ ch (toE₂ z₀) m₀ w₁ := by
      simp only [ch, hD_eq, Set.smul_set_union, Set.image_union]
      rw [(by simpa only [one_smul] using hP_im 1 : toE₂ '' P.carrier = _),
        (by simpa only [one_smul] using hQ'_im 1 : toE₂ '' Q'.carrier = _),
        hP_im r₀, hQ'_im r₀, hP_im (r₀ ^ 2), hQ'_im (r₀ ^ 2), hr0_z0, hr02_z0,
        show r₀ • (r₀ • z₂) = (r₀ ^ 2) • z₂ by rw [← mul_smul, ← sq],
        show (r₀ ^ 2) • (r₀ • z₂) = z₂ by rw [← mul_smul, ← pow_succ, hr03, one_smul]]
      simp only [w₀, w₁, w₂, m₀, m₁, m₂]; ext x; simp only [Set.mem_union]; tauto
    apply Set.Subset.antisymm
    · rw [hu_union]
      have hz0_in : toE₂ z₀ ∈ H := hu₀' ▸ combo3_mem_hull (hc_pos 0).le (hc_pos 1).le
        (hc_pos 2).le (by simpa [Fin.sum_univ_three, add_assoc] using hc1)
      have hseg {m a b : E₂} {s : ℝ} (ha : a ∈ ({w₀, w₁, w₂} : Set E₂))
          (hb : b ∈ ({w₀, w₁, w₂} : Set E₂)) (hs0 : 0 < s) (hs1 : s < 1)
          (hm : m = (1 - s) • a + s • b) : m ∈ H :=
        hm ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
          (sub_pos.mpr hs1).le hs0.le (by ring)
      have hm0_in := hseg (by simp [w₀]) (by simp [w₁]) hs0_pos hs0_lt hm0_eq
      have hm1_in := hseg (by simp [w₁]) (by simp [w₂]) hs1_pos hs1_lt hm1_eq
      have hm2_in := hseg (by simp [w₂]) (by simp [w₀]) hs2_pos hs2_lt hm2_eq
      refine Set.union_subset (Set.union_subset (Set.union_subset
        (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_ <;>
        refine convexHull_min ?_ (convex_convexHull ℝ _) <;> rintro y (rfl | rfl | rfl) <;>
        first | assumption | exact subset_convexHull ℝ _ (by simp [w₀, w₁, w₂])
    · intro x hx; rw [hu_union]; simp only [ch, Set.mem_union]
      rcases split_triangle_three hc_pos hc1 hu₀' hx with h01 | h12 | h20 <;>
        [rcases split_triangle_edge hs0_pos hs0_lt hm0_eq h01 with h | h;
         rcases split_triangle_edge hs1_pos hs1_lt hm1_eq h12 with h | h;
         rcases split_triangle_edge hs2_pos hs2_lt hm2_eq h20 with h | h] <;> tauto
  dsimp only [H] at hT₀_im
  ext z; rw [← toE₂_inj.mem_set_image, hT₀_im, ← htile_im', toE₂_inj.mem_set_image]

private def tFace (k : ℕ) (hk : 7 ≤ k) (γ : (pPoly k hk).triangleGroup) : Finset E₂ :=
  Finset.univ.image fun i ↦ toE₂ ((γ : PSL(2, ℝ)) • tVert k hk i)

private lemma r0Tile (k : ℕ) (hk : 7 ≤ k) {h : PSL(2, ℝ)}
    (hh : h = 1 ∨ h = (pPoly k hk).vertexReflectionComp 0 ∨
      h = (pPoly k hk).vertexReflectionComp 0 ^ 2) :
    (∃ a : Fin 3, ∀ i, h • tVert k hk i = tVert k hk (i + a)) ∧
      h • (tPoly k hk).carrier = (tPoly k hk).carrier := by
  let r₀ := (pPoly k hk).vertexReflectionComp 0; have hz := r0Z1 hk
  have hr₀_c : r₀ • (tPoly k hk).carrier = (tPoly k hk).carrier := by
    rw [← tile_eq_tPoly k hk, Set.smul_set_union, Set.smul_set_union, ← mul_smul, ← sq,
      ← mul_smul, ← pow_succ', (rPow k hk).1, one_smul]; ext z; simp only [Set.mem_union]; tauto
  rcases hh with rfl | rfl | rfl
  · exact ⟨⟨0, fun _ ↦ by simp⟩, one_smul _ _⟩
  · exact ⟨⟨2, fun i ↦ by fin_cases i <;> simp [tVert, hz.1, hz.2.2.1]⟩, hr₀_c⟩
  · exact ⟨⟨1, fun i ↦ by fin_cases i <;> simp [tVert, hz.2.1, hz.2.2.2]⟩,
      by rw [sq, mul_smul, hr₀_c, hr₀_c]⟩

private lemma tFace_r0 (k : ℕ) (hk : 7 ≤ k) (γ h : (pPoly k hk).triangleGroup)
    (hh : (h : PSL(2, ℝ)) = 1 ∨ (h : PSL(2, ℝ)) = (pPoly k hk).vertexReflectionComp 0 ∨
      (h : PSL(2, ℝ)) = (pPoly k hk).vertexReflectionComp 0 ^ 2) :
    tFace k hk (γ * h) = tFace k hk γ := by
  obtain ⟨⟨a, ha⟩, _⟩ := r0Tile k hk hh; ext x
  simp only [tFace, Finset.mem_image, Finset.mem_univ, true_and, Subgroup.coe_mul, mul_smul]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + a, by rw [← ha, hi]⟩,
    fun ⟨i, hi⟩ ↦ ⟨i - a, by rw [ha, sub_add_cancel, hi]⟩⟩

private lemma tFace_props (k : ℕ) (hk : 7 ≤ k) (γ : (pPoly k hk).triangleGroup) :
    (tFace k hk γ).card = 3 ∧ (∀ v ∈ tFace k hk γ, v ∈ Metric.ball (0 : E₂) 1) ∧
      AffineIndependent ℝ (fun v : tFace k hk γ ↦ (v : E₂)) ∧
      convexHull ℝ ((tFace k hk γ : Finset E₂) : Set E₂) =
        toE₂ '' ((γ : PSL(2, ℝ)) • (tPoly k hk).carrier) := by
  let tilePoly := tPoly k hk; let v₀ := tVert k hk
  let g_e2 : Fin 3 → E₂ := fun i ↦ toE₂ ((γ : PSL(2, ℝ)) • v₀ i)
  have hg_inj : Function.Injective g_e2 :=
    fun _ _ h ↦ tVert_inj k hk ((MulAction.injective (γ : PSL(2, ℝ))) (toE₂_inj h))
  have hg_aff : AffineIndependent ℝ g_e2 :=
    (image_uhpToKlein_convexPolygon_three ((γ : PSL(2, ℝ)) • tilePoly)
      (v := fun i ↦ (γ : PSL(2, ℝ)) • v₀ i) fun i ↦ by rw [tilePoly.vertex_smul]; rfl).1.2
  let f : tFace k hk γ → Fin 3 := fun x ↦ (Finset.mem_image.mp x.2).choose
  have hf_eq (x : tFace k hk γ) : g_e2 (f x) = x.1 := (Finset.mem_image.mp x.2).choose_spec.2
  refine ⟨by rw [tFace, Finset.card_image_of_injective _ hg_inj, Finset.card_fin],
    fun x hx ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; exact (uhpToKlein _).toBall.2,
    (show (fun v : tFace k hk γ ↦ (v : E₂)) = g_e2 ∘ f from funext fun x ↦ (hf_eq x).symm) ▸
      hg_aff.comp_embedding ⟨f, fun x y hxy ↦ Subtype.ext (by rw [← hf_eq x, hxy, hf_eq y])⟩, ?_⟩
  rw [show ((tFace k hk γ : Finset E₂) : Set E₂) = {g_e2 0, g_e2 1, g_e2 2} by
    ext x; simp [tFace, g_e2, v₀, Fin.exists_fin_succ, eq_comm]]
  exact (image_uhpToKlein_convexPolygon_smul_three tilePoly (v := v₀) (fun _ ↦ rfl) _).symm

private def tPair (k : ℕ) (hk : 7 ≤ k) : (tPoly k hk).SidePairing :=
  let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0
  let r₂ := P.vertexReflectionComp 2; let z₁ := pVert k hk 1
  have hp := r0Pow hk; have hz := r0Z1 hk; have hrel := r21Rel k hk
  have hr22 : r₂ * r₂ = 1 := by rw [← sq, (rPow k hk).2.2]
  { pair := Equiv.refl (Fin 3), pair_pair := fun _ ↦ rfl
    map := ![r₂, (r₀ ^ 2) * r₂ * r₀, r₀ * r₂ * (r₀ ^ 2)]
    map_pair := fun i ↦ eq_inv_of_mul_eq_one_left <| by
      fin_cases i <;> dsimp
      · exact hr22
      · rw [show (r₀ ^ 2 * r₂ * r₀) * (r₀ ^ 2 * r₂ * r₀) =
            r₀ ^ 2 * (r₂ * (r₀ * r₀ ^ 2) * r₂) * r₀ by group,
          hp.1, mul_one, hr22, mul_one, hp.2.1]
      · rw [show (r₀ * r₂ * r₀ ^ 2) * (r₀ * r₂ * r₀ ^ 2) =
            r₀ * (r₂ * (r₀ ^ 2 * r₀) * r₂) * r₀ ^ 2 by group,
          hp.2.1, mul_one, hr22, mul_one, hp.1]
    map_smul_vertex := fun i ↦ by
      dsimp only at hz hrel; fin_cases i <;> simp [tPoly, tVert, Sum.smul_inl, mul_smul, P, r₀,
        r₂, hz.1, hz.2.1, hz.2.2.2, hrel.1]
    map_smul_vertex_add_one := fun i ↦ by
      dsimp only at hz hrel; fin_cases i <;> simp [tPoly, tVert, Sum.smul_inl, mul_smul, P, r₀,
        r₂, hz.2.2.1, hrel.2.1] }

private lemma classify_overlap (k : ℕ) (hk : 7 ≤ k) {g : PSL(2, ℝ)}
    (hg : g ∈ (pPoly k hk).triangleGroup)
    (hw : ∃ w ∈ (tPoly k hk).carrier ∩ g • (tPoly k hk).carrier, w ∉ Set.range (tVert k hk)) :
    (g = 1 ∨ g = (pPoly k hk).vertexReflectionComp 0 ∨
      g = (pPoly k hk).vertexReflectionComp 0 ^ 2) ∨ ∃ i : Fin 3, ∃ h : PSL(2, ℝ),
      (h = 1 ∨ h = (pPoly k hk).vertexReflectionComp 0 ∨
        h = (pPoly k hk).vertexReflectionComp 0 ^ 2) ∧ g = (tPair k hk).map i * h := by
  let P := pPoly k hk; let r₀ := P.vertexReflectionComp 0; let D := pDbl k hk
  let tilePoly := tPoly k hk; let σ_T := tPair k hk
  let U := interior D.carrier ∪ r₀ • interior D.carrier ∪ (r₀ ^ 2) • interior D.carrier
  have hr₀_mem := P.vertexReflectionComp_mem_triangleGroup 0; have hdisj := (pDbl_props k hk).2.1
  have hU_open : IsOpen U :=
    (isOpen_interior.union (isOpen_interior.smul r₀)).union (isOpen_interior.smul (r₀ ^ 2))
  have hU_clos : closure U = tilePoly.carrier := by rw [closure_union, closure_union,
    closure_smul, closure_smul, D.closure_interior_carrier, ← tile_eq_tPoly k hk]
  have hU_inter {q : PSL(2, ℝ)} (hq : q ∈ P.triangleGroup) (hne : (U ∩ q • U).Nonempty) :
      q = 1 ∨ q = r₀ ∨ q = r₀ ^ 2 := by
    obtain ⟨z, hz1, hz2⟩ := hne
    have hsplit {q' : PSL(2, ℝ)} (h : z ∈ q' • interior D.carrier ∪
        (q' * r₀) • interior D.carrier ∪ (q' * r₀ ^ 2) • interior D.carrier) :
        ∃ a : PSL(2, ℝ), (a = 1 ∨ a = r₀ ∨ a = r₀ ^ 2) ∧ z ∈ (q' * a) • interior D.carrier := by
      rcases h with (h | h) | h <;> [exact ⟨1, Or.inl rfl, by rwa [mul_one]⟩;
        exact ⟨r₀, Or.inr (Or.inl rfl), h⟩; exact ⟨r₀ ^ 2, Or.inr (Or.inr rfl), h⟩]
    obtain ⟨a, ha, hza⟩ := hsplit (q' := 1) (by simpa only [U, one_smul, one_mul] using hz1)
    obtain ⟨b, hb, hzb⟩ := hsplit (q' := q) (by simpa only [U, Set.smul_set_union,
      ← mul_smul] using hz2)
    have hmem {c : PSL(2, ℝ)} (hc : c = 1 ∨ c = r₀ ∨ c = r₀ ^ 2) : c ∈ P.triangleGroup := by
      rcases hc with rfl | rfl | rfl <;> [exact one_mem _; exact hr₀_mem; exact pow_mem hr₀_mem 2]
    have hqb := ConvexPolygon.eq_of_smul_interior_inter_smul_carrier_nonempty hdisj (hmem ha)
      (mul_mem hq (hmem hb)) ⟨z, by rwa [one_mul] at hza, Set.smul_set_mono interior_subset hzb⟩
    obtain ⟨h12, h21, hi1, hi2, h22⟩ := r0Pow hk
    change q = 1 ∨ q = P.vertexReflectionComp 0 ∨ q = P.vertexReflectionComp 0 ^ 2
    rw [eq_mul_inv_of_mul_eq hqb.symm]; dsimp only [r₀, P] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp only [mul_one,
      one_mul, inv_one, h12, h21, hi1, hi2, ← sq, one_pow, h22, true_or, or_true]
  obtain ⟨w, ⟨hwT, hw_g⟩, hwV⟩ := hw
  have hcl {A : Set UpperHalfPlane} (hA : w ∈ interior (closure A)) : (A ∩ g • U).Nonempty := by
    obtain ⟨x, hxA, hgx⟩ := mem_closure_iff.mp
      (by rwa [closure_smul, hU_clos] : w ∈ closure (g • U)) _ isOpen_interior hA
    obtain ⟨y, hy_g, hyA⟩ := mem_closure_iff.mp (interior_subset hxA) _ (hU_open.smul g) hgx
    exact ⟨y, hyA, hy_g⟩
  rcases tilePoly.mem_interior_or_mem_side_or_vertex_eq_inl hwT with
      h_int | ⟨i, _, _, _⟩ | ⟨j, hj⟩
  · exact Or.inl (hU_inter hg (hcl (hU_clos.symm ▸ h_int)))
  · obtain ⟨y, hy_union, hy_g⟩ := hcl (A := U ∪ σ_T.map i • U) (by
      rw [closure_union, closure_smul, hU_clos]
      exact σ_T.mem_interior_union_smul_carrier_of_mem_side i (by simpa [σ_T, tPair])
        (by simpa [σ_T, tPair]) (by simpa [σ_T, tPair]))
    have hmap_mem : σ_T.map i ∈ P.triangleGroup := by
      have h2 := P.vertexReflectionComp_mem_triangleGroup 2
      fin_cases i <;> [exact h2; exact mul_mem (mul_mem (pow_mem hr₀_mem 2) h2) hr₀_mem;
        exact mul_mem (mul_mem hr₀_mem h2) (pow_mem hr₀_mem 2)]
    rcases hy_union with hyU | hy_m
    · exact Or.inl (hU_inter hg ⟨y, hyU, hy_g⟩)
    · exact Or.inr ⟨i, (σ_T.map i)⁻¹ * g, hU_inter (mul_mem (inv_mem hmap_mem) hg)
        ⟨(σ_T.map i)⁻¹ • y, Set.mem_smul_set_iff_inv_smul_mem.mp hy_m,
          by rw [mul_smul]; exact Set.smul_mem_smul_set hy_g⟩,
        by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
  · exfalso; change Sum.inl (tVert k hk j) = Sum.inl w at hj; exact hwV ⟨j, Sum.inl.inj hj⟩

private lemma inter_hull (k : ℕ) (hk : 7 ≤ k) :
    ∀ t₁ ∈ Set.range (tFace k hk), ∀ t₂ ∈ Set.range (tFace k hk),
      convexHull ℝ (t₁ : Set E₂) ∩ convexHull ℝ (t₂ : Set E₂) =
        convexHull ℝ ((t₁ ∩ t₂ : Finset E₂) : Set E₂) := by
  rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩; refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  let P := pPoly k hk; let tilePoly := tPoly k hk; let σ_T := tPair k hk; let v₀ := tVert k hk
  have hmem_F (δ : P.triangleGroup) (j : Fin 3) : toE₂ ((δ : PSL(2, ℝ)) • v₀ j) ∈ tFace k hk δ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have him_inter (a b : P.triangleGroup) :
      convexHull ℝ (tFace k hk a : Set E₂) ∩ convexHull ℝ (tFace k hk b : Set E₂) =
        toE₂ '' ((a : PSL(2, ℝ)) •
          (tilePoly.carrier ∩ ((a : PSL(2, ℝ))⁻¹ * b) • tilePoly.carrier)) := by
    rw [(tFace_props k hk a).2.2.2, (tFace_props k hk b).2.2.2, ← Set.image_inter toE₂_inj,
      Set.smul_set_inter, ← mul_smul, mul_inv_cancel_left]
  have h_half (a b : P.triangleGroup) (hw : ∃ w ∈ tilePoly.carrier ∩
      ((a : PSL(2, ℝ))⁻¹ * b) • tilePoly.carrier, w ∉ Set.range v₀) :
      convexHull ℝ (tFace k hk a : Set E₂) ∩ convexHull ℝ (tFace k hk b : Set E₂) ⊆
        convexHull ℝ ((tFace k hk a ∩ tFace k hk b : Finset E₂) : Set E₂) := by
    let g : PSL(2, ℝ) := (a : PSL(2, ℝ))⁻¹ * (b : PSL(2, ℝ))
    have hg : g ∈ P.triangleGroup := mul_mem (inv_mem a.2) b.2; rw [him_inter a b]
    change toE₂ '' ((a : PSL(2, ℝ)) • (tilePoly.carrier ∩ g • tilePoly.carrier)) ⊆ _
    rcases classify_overlap k hk hg hw with h_r0 | ⟨i, h, hh, hg_eq⟩
    · rw [show tFace k hk b = tFace k hk a from
          (show b = a * ⟨g, hg⟩ from Subtype.ext (by simp [g])) ▸ tFace_r0 k hk a ⟨g, hg⟩ h_r0,
        (r0Tile k hk h_r0).2, Set.inter_self, ← (tFace_props k hk a).2.2.2, Finset.inter_self]
    · have h_side_inter : tilePoly.carrier ∩ σ_T.map i • tilePoly.carrier = tilePoly.side i :=
        Set.Subset.antisymm (tilePoly.carrier_inter_range_sideGeodesic i ▸ Set.subset_inter
          Set.inter_subset_left (by simpa [σ_T, tPair] using
            σ_T.inter_smul_carrier_subset_range_sideGeodesic i))
          (by simpa [σ_T, tPair] using σ_T.side_subset_inter_smul_carrier i)
      have hside_seg : tilePoly.side i = UpperHalfPlane.geodesicSegment (v₀ i) (v₀ (i + 1)) := by
        rw [tilePoly.side_def]; exact extGeodesicSegment_inl_inl _ _
      rw [hg_eq, mul_smul, (r0Tile k hk hh).2, h_side_inter, hside_seg, smul_geodesicSegment,
        image_uhpToKlein_geodesicSegment, ← convexHull_pair]
      have hh_inv : h⁻¹ = 1 ∨ h⁻¹ = P.vertexReflectionComp 0 ∨
          h⁻¹ = P.vertexReflectionComp 0 ^ 2 := by
        have hp := r0Pow hk; rcases hh with rfl | rfl | rfl <;> simp [P, hp.2.2.1, hp.2.2.2.1]
      obtain ⟨c, hc⟩ := (r0Tile k hk hh_inv).1
      have hb_eq : (b : PSL(2, ℝ)) = (a : PSL(2, ℝ)) * σ_T.map i * h := by
        simp only [g] at hg_eq; rw [mul_assoc, ← hg_eq, ← mul_assoc, mul_inv_cancel, one_mul]
      have hsw1 : σ_T.map i • v₀ i = v₀ (i + 1) := by
        simpa [σ_T, tPair, tPoly, v₀, Sum.smul_inl] using σ_T.map_smul_vertex i
      have hsw2 : σ_T.map i • v₀ (i + 1) = v₀ i := by
        simpa [σ_T, tPair, tPoly, v₀, Sum.smul_inl] using σ_T.map_smul_vertex_add_one i
      have hc' (j : Fin 3) : h • v₀ (j + c) = v₀ j := by
        dsimp only [v₀]; rw [← hc j, smul_inv_smul]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (rfl | rfl) <;>
        refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hmem_F a _, ?_⟩))
      · simpa only [hb_eq, mul_smul, hc', hsw2] using hmem_F b (i + 1 + c)
      · simpa only [hb_eq, mul_smul, hc', hsw1] using hmem_F b (i + c)
  by_cases hw1 : ∃ w ∈ tilePoly.carrier ∩ ((γ₁ : PSL(2, ℝ))⁻¹ * γ₂) • tilePoly.carrier,
      w ∉ Set.range v₀
  · exact h_half γ₁ γ₂ hw1
  · by_cases hw2 : ∃ w ∈ tilePoly.carrier ∩ ((γ₁ : PSL(2, ℝ))⁻¹ * γ₂) • tilePoly.carrier,
        ((γ₁ : PSL(2, ℝ))⁻¹ * γ₂)⁻¹ • w ∉ Set.range v₀
    · obtain ⟨w, ⟨hw_left, hwg⟩, hwV⟩ := hw2
      simpa only [Set.inter_comm, Finset.inter_comm] using h_half γ₂ γ₁ ⟨_,
        ⟨Set.mem_smul_set_iff_inv_smul_mem.mp hwg, by
          rw [Set.mem_smul_set_iff_inv_smul_mem]; simpa [mul_assoc, ← mul_smul] using hw_left⟩,
        hwV⟩
    · push Not at hw1; rw [him_inter γ₁ γ₂]; rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨j₁, hj₁⟩ := hw1 w hw; obtain ⟨j₂, hj₂⟩ := by_contra fun hc ↦ hw2 ⟨w, hw, hc⟩
      refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hj₁ ▸ hmem_F γ₁ j₁,
        by dsimp only; rw [show (γ₁ : PSL(2, ℝ)) • w = (γ₂ : PSL(2, ℝ)) • v₀ j₂ by
             rw [hj₂, ← mul_smul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]]
           exact hmem_F γ₂ j₂⟩))

private lemma locFin (k : ℕ) (hk : 7 ≤ k) : ∀ K : Set KB, Bornology.IsBounded K →
    {t ∈ Set.range (tFace k hk) |
      (convexHull ℝ (t : Set E₂) ∩ ((fun u : KB ↦ u.toBall.1) '' K)).Nonempty}.Finite := by
  intro K hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall (uhpToKlein UpperHalfPlane.I)).mp hK
  let g_r₀ : (pPoly k hk).triangleGroup :=
    ⟨_, (pPoly k hk).vertexReflectionComp_mem_triangleGroup 0⟩
  let S_D : Set (pPoly k hk).triangleGroup :=
    {δ | ((δ : PSL(2, ℝ)) • (pDbl k hk).carrier ∩ Metric.closedBall UpperHalfPlane.I R).Nonempty}
  have hS_D : S_D.Finite :=
    (pDbl_props k hk).1.finite_nonempty_inter_compact (isCompact_closedBall _ R)
  refine ((Set.finite_iUnion fun i : Fin 3 ↦ hS_D.image fun δ ↦ δ * (g_r₀ ^ (i : ℕ))⁻¹).image
    (tFace k hk)).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, x, hx_hull, v, hvK, rfl⟩
  rw [(tFace_props k hk γ).2.2.2] at hx_hull; obtain ⟨z, hz_tile, hzx⟩ := hx_hull
  have hz_ball : z ∈ Metric.closedBall UpperHalfPlane.I R := by
    rw [Metric.mem_closedBall, ← dist_uhpToKlein, KleinBall.ext hzx]
    exact Metric.mem_closedBall.mp (hKR hvK)
  obtain ⟨w, hw, hwz⟩ := hz_tile; rw [← tile_eq_tPoly k hk] at hw
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, w ∈ (g_r₀.1 ^ (i : ℕ)) • (pDbl k hk).carrier := by
    rcases hw with (h | h) | h <;> [exact ⟨0, by simpa using h⟩;
      exact ⟨1, by simpa [g_r₀] using h⟩; exact ⟨2, by simpa [g_r₀] using h⟩]
  have hzi : z ∈ ((γ * g_r₀ ^ (i : ℕ) : (pPoly k hk).triangleGroup) : PSL(2, ℝ)) •
      (pDbl k hk).carrier :=
    (hwz ▸ by rw [Subgroup.coe_mul, Subgroup.coe_pow, mul_smul]; exact Set.smul_mem_smul_set hi)
  exact ⟨γ * g_r₀ ^ (i : ℕ) * (g_r₀ ^ (i : ℕ))⁻¹,
    Set.mem_iUnion.mpr ⟨i, ⟨γ * g_r₀ ^ (i : ℕ), ⟨z, hzi, hz_ball⟩, rfl⟩⟩, by simp [mul_assoc]⟩

/-- The locally finite equilateral hyperbolic triangulation of the Beltrami–Klein disk of vertex
degree `k` (`k ≥ 7`), constructed from the `(2, 3, k)` triangle group `P.triangleGroup`. -/
def equilateralHyperbolicTriangulation (k : ℕ) (hk : 7 ≤ k) : HyperbolicTriangulation where
  faces := Set.range (tFace k hk)
  card_eq_three := by rintro _ ⟨γ, rfl⟩; exact (tFace_props k hk γ).1
  vertices_mem_ball := by rintro _ ⟨γ, rfl⟩; exact (tFace_props k hk γ).2.1
  affineIndependent := by rintro _ ⟨γ, rfl⟩; exact (tFace_props k hk γ).2.2.1
  iUnion_convexHull := Set.Subset.antisymm (Set.iUnion₂_subset fun _ ⟨γ, hγ⟩ ↦
      hγ ▸ convexHull_min (tFace_props k hk γ).2.1 (convex_ball 0 1)) fun x hx ↦ by
    let z := uhpToKleinEquiv.symm (KleinBall.ofBall ⟨x, hx⟩)
    obtain ⟨γ, w, hw, hwz⟩ := Set.mem_iUnion.mp ((pDbl_props k hk).2.2 ▸ Set.mem_univ z)
    refine Set.mem_iUnion₂.mpr ⟨tFace k hk γ, ⟨γ, rfl⟩, (tFace_props k hk γ).2.2.2 ▸ ?_⟩
    exact ⟨z, ⟨w, (tile_eq_tPoly k hk ▸ Set.subset_union_left.trans Set.subset_union_left) hw,
      hwz⟩, congrArg (fun v : KB ↦ v.toBall.1) (uhpToKlein_uhpToKleinEquiv_symm _)⟩
  inter_convexHull := inter_hull k hk
  locallyFinite := locFin k hk

/-! ### Section 3: Regularity (`degree k`), Angle `2 * π / k`, and Equilateral Edge Length -/

private lemma pow_z1 {k : ℕ} (hk : 7 ≤ k) (n : ℕ) :
    ((pPoly k hk).vertexReflectionComp 1 ^ n) • pVert k hk 1 = pVert k hk 1 := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, mul_smul, rSmulV k hk 1, ih]

private lemma stab_z1 (k : ℕ) (hk : 7 ≤ k) {g : PSL(2, ℝ)} (hg : g ∈ (pPoly k hk).triangleGroup) :
    g • pVert k hk 1 = pVert k hk 1 ↔
      ∃ m : Fin k, g = (pPoly k hk).vertexReflectionComp 1 ^ (m : ℕ) := by
  let P := pPoly k hk; let r₁ := P.vertexReflectionComp 1
  have hr1k : r₁ ^ k = 1 := (rPow k hk).2.1
  let σ := P.doubleTriangleSidePairing (pAng0 k hk) (pAng1 k hk)
  have hD2 : (pDbl k hk).vertex 2 = .inl (pVert k hk 1) :=
    (congrFun (P.doubleTriangle_vertex (h₀ := pAng0 k hk) (h₁ := pAng1 k hk)) 2).trans
      (pVert_spec k hk 1)
  have hcyc : σ.cycleMap 2 = r₁⁻¹ := by
    dsimp only [r₁]
    rw [P.doubleTriangleSidePairing_cycleMap_two, P.vertexReflectionComp_one,
      geodesicReflectionComp_inv]
  rw [σ.smul_eq_self_iff_mem_zpowers_cycleMap hD2
      (fun i ↦ P.doubleTriangleSidePairing_map_mem_triangleGroup i) (pDbl_props k hk).2.1 hg,
    hcyc, Subgroup.zpowers_inv]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨(m : ℤ), by dsimp only; rw [zpow_natCast, hm]⟩⟩
  have heq : r₁ ^ n = r₁ ^ ((n % (k : ℤ)).toNat) := by
    have hkz : r₁ ^ (k : ℤ) = 1 := by exact_mod_cast hr1k
    conv_lhs =>
      rw [← Int.mul_ediv_add_emod n k, zpow_add, zpow_mul, hkz, one_zpow, one_mul,
        ← Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity)), zpow_natCast]
  refine ⟨⟨(n % (k : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg n (by positivity))).mpr
    (Int.emod_lt_of_pos n (by positivity))⟩, by change r₁ ^ n = g at hn; rw [← hn, heq]⟩

private lemma face_vert_eq (k : ℕ) (hk : 7 ≤ k) (δ : (pPoly k hk).triangleGroup) {x : E₂}
    (hx : x ∈ tFace k hk δ) : ∃ δ' : (pPoly k hk).triangleGroup,
      tFace k hk δ' = tFace k hk δ ∧ x = toE₂ ((δ' : PSL(2, ℝ)) • pVert k hk 1) := by
  let g_r₀ : (pPoly k hk).triangleGroup :=
    ⟨_, (pPoly k hk).vertexReflectionComp_mem_triangleGroup 0⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; fin_cases i
  · exact ⟨δ, rfl, hi.symm⟩
  · exact ⟨δ * g_r₀ ^ 2, tFace_r0 k hk δ (g_r₀ ^ 2) (Or.inr (Or.inr (by simp [g_r₀]))),
      by rw [← hi, Subgroup.coe_mul, Subgroup.coe_pow, mul_smul]; rfl⟩
  · exact ⟨δ * g_r₀, tFace_r0 k hk δ g_r₀ (Or.inr (Or.inl rfl)),
      by rw [← hi, Subgroup.coe_mul, mul_smul]; rfl⟩

/-- Every vertex of `equilateralHyperbolicTriangulation k hk` has degree `k` in its 1-skeleton. -/
theorem equilateralHyperbolicTriangulation_degree (k : ℕ) (hk : 7 ≤ k)
    (p : (equilateralHyperbolicTriangulation k hk).vertices) :
    Nat.card ((equilateralHyperbolicTriangulation k hk).oneSkeleton.neighborSet p) = k := by
  let T := equilateralHyperbolicTriangulation k hk; let P := pPoly k hk
  let r₀ := P.vertexReflectionComp 0; let r₁ := P.vertexReflectionComp 1; let z₁ := pVert k hk 1
  let g_r₁ : P.triangleGroup := ⟨r₁, P.vertexReflectionComp_mem_triangleGroup 1⟩
  obtain ⟨t, ht, hpt⟩ := (T.mem_vertices_iff p).mp p.2
  rcases (ht : t ∈ Set.range (tFace k hk)) with ⟨δ, rfl⟩
  obtain ⟨γ, _, hγ_eq⟩ := face_vert_eq k hk δ hpt
  change (p : E₂) = toE₂ ((γ : PSL(2, ℝ)) • z₁) at hγ_eq
  have hmem_v (g : P.triangleGroup) (i : Fin 3) :
      toE₂ ((g : PSL(2, ℝ)) • tVert k hk i) ∈ T.vertices :=
    (T.mem_vertices_iff _).mpr ⟨tFace k hk g, ⟨g, rfl⟩, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
  let f : Fin k → T.oneSkeleton.neighborSet p := fun m ↦
    let gm := γ * g_r₁ ^ (m : ℕ)
    have hq_mem : toE₂ ((gm : PSL(2, ℝ)) • (r₀ • z₁)) ∈ T.vertices := hmem_v gm 2
    have hfix : (gm : PSL(2, ℝ)) • z₁ = (γ : PSL(2, ℝ)) • z₁ := by
      change ((γ : PSL(2, ℝ)) * r₁ ^ (m : ℕ)) • z₁ = _; rw [mul_smul, pow_z1 hk]
    have hp_mem : (p : E₂) ∈ tFace k hk gm :=
      hγ_eq ▸ hfix ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    have hne : p ≠ ⟨toE₂ ((gm : PSL(2, ℝ)) • (r₀ • z₁)), hq_mem⟩ := fun h ↦
      (r0Z1_ne k hk).1 ((MulAction.injective (gm : PSL(2, ℝ)))
        (hfix.trans (toE₂_inj (hγ_eq.symm.trans (congrArg Subtype.val h))))).symm
    ⟨⟨toE₂ ((gm : PSL(2, ℝ)) • (r₀ • z₁)), hq_mem⟩, (T.oneSkeleton_adj_iff _ _).mpr
      ⟨hne, tFace k hk gm, ⟨gm, rfl⟩, hp_mem, Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩⟩⟩
  have hf_inj : Function.Injective f := by
    have h_le {m₁ m₂ : Fin k} (hle : (m₂ : ℕ) ≤ (m₁ : ℕ)) (h : f m₁ = f m₂) : m₁ = m₂ := by
      have hv0 := toE₂_inj (congrArg (fun x ↦ x.1.1) h); dsimp only [g_r₁, r₁] at hv0
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow,
        mul_smul, mul_smul] at hv0
      have hv' := (MulAction.injective (γ : PSL(2, ℝ))) hv0
      change (r₁ ^ (m₁ : ℕ)) • (r₀ • z₁) = (r₁ ^ (m₂ : ℕ)) • (r₀ • z₁) at hv'
      have hsub : (r₁ ^ ((m₁ : ℕ) - (m₂ : ℕ))) • (r₀ • z₁) = r₀ • z₁ := by
        rw [← Nat.add_sub_cancel' hle, pow_add, mul_smul] at hv'
        exact MulAction.injective (r₁ ^ (m₂ : ℕ)) hv'
      have h1 := Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
        (pow_z1 hk ((m₁ : ℕ) - (m₂ : ℕ))) hsub (r0Z1_ne k hk).1
      have hdvd : k ∣ ((m₁ : ℕ) - (m₂ : ℕ)) := by
        conv_lhs => rw [← (rOrder k hk).2.1]
        exact orderOf_dvd_iff_pow_eq_one.mpr h1
      exact Fin.ext (by have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
    intro m₁ m₂ h; rcases le_total (m₂ : ℕ) (m₁ : ℕ) with hle | hle <;>
      [exact h_le hle h; exact (h_le hle h.symm).symm]
  have hf_surj : Function.Surjective f := fun ⟨q, hq⟩ ↦ by
    obtain ⟨hne, t', ht', hpF, hqF⟩ := (T.oneSkeleton_adj_iff _ _).mp hq
    rcases (ht' : t' ∈ Set.range (tFace k hk)) with ⟨δ, rfl⟩
    obtain ⟨δ', hF_eq, hδ'_eq⟩ := face_vert_eq k hk δ hpF
    have hstab : ((γ⁻¹ * δ' : P.triangleGroup) : PSL(2, ℝ)) • z₁ = z₁ := by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] using
        (toE₂_inj (hγ_eq.symm.trans hδ'_eq)).symm
    obtain ⟨m, hm⟩ := (stab_z1 k hk (γ⁻¹ * δ').2).mp hstab
    have hδ'_mul : (δ' : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * r₁ ^ (m : ℕ) := by rw [← hm]; simp
    rw [← hF_eq] at hqF; obtain ⟨j, _, hqz⟩ := Finset.mem_image.mp hqF
    fin_cases j
    · exact absurd (Subtype.ext (hδ'_eq.trans hqz)) hne
    · refine ⟨⟨((m : ℕ) + 1) % k, Nat.mod_lt _ (by omega)⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hpow : r₁ ^ (((m : ℕ) + 1) % k) = r₁ ^ ((m : ℕ) + 1) := by
        conv_rhs =>
          rw [← Nat.div_add_mod ((m : ℕ) + 1) k, pow_add, pow_mul, (rPow k hk).2.1, one_pow,
            one_mul]
      change toE₂ (((γ * g_r₁ ^ (((m : ℕ) + 1) % k) : P.triangleGroup) : PSL(2, ℝ)) •
        (r₀ • z₁)) = (q : E₂)
      rw [← hqz, hδ'_mul]; apply congrArg toE₂; have hrel := (r21Rel k hk).2.2.1
      rw [Subgroup.coe_mul, Subgroup.coe_pow, hpow, pow_succ, mul_smul, mul_smul]
      dsimp only [r₀, r₁, z₁, P]; rw [hrel, ← mul_smul]; rfl
    · refine ⟨m, Subtype.ext (Subtype.ext ?_)⟩
      change toE₂ (((γ * g_r₁ ^ (m : ℕ) : P.triangleGroup) : PSL(2, ℝ)) • (r₀ • z₁)) = (q : E₂)
      rw [← hqz, hδ'_mul]; apply congrArg toE₂; rw [Subgroup.coe_mul, Subgroup.coe_pow]; rfl
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm.trans (Nat.card_fin k)

private lemma eq_geodesicBetween_of_mem_seg {z y w : UpperHalfPlane}
    (hw : w ∈ UpperHalfPlane.geodesicSegment z y) (hzw : z ≠ w) :
    geodesicBetween z y = geodesicBetween z w := by
  rw [UpperHalfPlane.mem_geodesicSegment_iff] at hw; obtain ⟨t, ⟨ht0, _⟩, htw⟩ := hw
  have h0 := geodesicLine_geodesicBetween_zero z y
  exact eq_geodesicBetween_of_geodesicLine_eq hzw h0 ((by
    rw [← h0, ← htw, dist_geodesicLine, zero_sub, abs_neg,
      abs_of_nonneg ht0] : dist z w = t) ▸ htw)

private lemma base_ang (k : ℕ) (hk : 7 ≤ k) :
    let r₀ := (pPoly k hk).vertexReflectionComp 0; let z₁ := pVert k hk 1
    z₁.interiorAngle ((r₀ ^ 2) • z₁) (r₀ • z₁) = 2 * π / k := by
  intro r₀ z₁; let P := pPoly k hk; let D := pDbl k hk; let z₂ := pVert k hk 2
  have hD_ang : D.interiorAngle 2 = 2 * π / k := by
    rw [show D = P.doubleTriangle (pAng0 k hk) (pAng1 k hk) from rfl,
      ConvexPolygon.interiorAngle_doubleTriangle_two, (pAngles k hk).2.1]; ring
  have h0 := P.doubleTriangle_vertex (h₀ := pAng0 k hk) (h₁ := pAng1 k hk)
  have hD1 : D.vertex 1 = .inl (r₀ • z₂) := by
    have h1 := congrFun h0 1; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rwa [pVert_spec k hk 2, extGeodesicReflection_inl, ← (r21Rel k hk).2.2.2] at h1
  have hD_va : D.interiorAngle 2 = z₁.interiorAngle (r₀ • z₂) z₂ := by
    rw [ConvexPolygon.interiorAngle_def, show (2 - 1 : Fin 4) = 1 by decide,
      show (2 + 1 : Fin 4) = 3 by decide, hD1]; dsimp only [D, pDbl]
    rw [(congrFun h0 2).trans (pVert_spec k hk 1), (congrFun h0 3).trans (pVert_spec k hk 2),
      vertexAngle_inl_inl_inl]
  have hr0z2_seg : r₀ • z₂ ∈ UpperHalfPlane.geodesicSegment z₁ (r₀ • z₁) := by
    have hs := Set.smul_mem_smul_set (a := r₀) (z2Seg k hk).1; dsimp only [P, r₀, z₁, z₂] at hs ⊢
    rwa [smul_geodesicSegment, (r0Z1 hk).1, UpperHalfPlane.geodesicSegment_comm] at hs
  rw [UpperHalfPlane.interiorAngle_def, (z2Seg k hk).2,
    eq_geodesicBetween_of_mem_seg hr0z2_seg (r0Z2_ne k hk).2.symm,
    ← UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_comm, ← hD_va, hD_ang]

/-- Every hyperbolic interior angle of every face of `equilateralHyperbolicTriangulation k hk`
equals `2 * π / k`. -/
theorem equilateralHyperbolicTriangulation_interiorAngle (k : ℕ) (hk : 7 ≤ k)
    {t : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht : t ∈ (equilateralHyperbolicTriangulation k hk).faces)
    {u v w : (equilateralHyperbolicTriangulation k hk).vertices}
    (hu : (u : EuclideanSpace ℝ (Fin 2)) ∈ t) (hv : (v : EuclideanSpace ℝ (Fin 2)) ∈ t)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) ∈ t) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (equilateralHyperbolicTriangulation k hk).hyperbolicInteriorAngle u v w = 2 * π / k := by
  let T := equilateralHyperbolicTriangulation k hk; let r₀ := (pPoly k hk).vertexReflectionComp 0
  change t ∈ Set.range (tFace k hk) at ht; rcases ht with ⟨γ, rfl⟩
  have hmem_v {x : T.vertices} (hx : (x : E₂) ∈ tFace k hk γ) : ∃ i : Fin 3,
      (x : E₂) = toE₂ ((γ : PSL(2, ℝ)) • tVert k hk i) ∧ T.hyperboloidPoint x =
        BirkhoffGeometry.upperHalfPlaneToHyperboloid ((γ : PSL(2, ℝ)) • tVert k hk i) := by
    obtain ⟨i, _, hax⟩ := Finset.mem_image.mp hx
    exact ⟨i, hax.symm, by rw [T.hyperboloidPoint_def, show T.kleinPoint x =
        uhpToKlein ((γ : PSL(2, ℝ)) • tVert k hk i) from KleinBall.ext
          (by simpa [T.val_kleinPoint] using hax.symm)]; exact uhpToKlein_symm_toHyperboloid _⟩
  obtain ⟨i, hau, hpa⟩ := hmem_v hu; obtain ⟨j, hbv, hpb⟩ := hmem_v hv
  obtain ⟨l, hcw, hpc⟩ := hmem_v hw
  have hij : i ≠ j := fun h ↦ huv (Subtype.ext (hau.trans (by rw [h, hbv])))
  have hil : i ≠ l := fun h ↦ huw (Subtype.ext (hau.trans (by rw [h, hcw])))
  have hjl : j ≠ l := fun h ↦ hvw (Subtype.ext (hbv.trans (by rw [h, hcw])))
  let a := tVert k hk i; let b := tVert k hk j; let c := tVert k hk l
  have hab : a ≠ b := (tVert_inj k hk).ne hij; have hac : a ≠ c := (tVert_inj k hk).ne hil
  rw [T.hyperbolicInteriorAngle_def, hpa, hpb, hpc,
    ← BirkhoffGeometry.hyperboloidPlaneAngle_apply,
    ← BirkhoffGeometry.poincarePlaneAngle_eq_hyperboloidPlaneAngle
      ((MulAction.injective (γ : PSL(2, ℝ))).ne hab)
      ((MulAction.injective (γ : PSL(2, ℝ))).ne hac),
    BirkhoffGeometry.poincarePlaneAngle_apply, interiorAngle_smul (γ : PSL(2, ℝ)) hab hac]
  have hr₀ := r0Z1 hk; have hb := base_ang k hk; dsimp only [a, b, c, tVert] at hab hac ⊢
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all only [ne_eq, not_true_eq_false] <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] at hab hac ⊢ <;>
    first | exact hb | exact (UpperHalfPlane.interiorAngle_comm _ _ _).trans hb |
      (rw [← interiorAngle_smul r₀ hab hac, hr₀.1, hr₀.2.2.1];
        first | exact hb | exact (UpperHalfPlane.interiorAngle_comm _ _ _).trans hb) |
      (rw [← interiorAngle_smul (r₀ ^ 2) hab hac, hr₀.2.1, hr₀.2.2.2];
        first | exact hb | exact (UpperHalfPlane.interiorAngle_comm _ _ _).trans hb)

/-- Every edge of the 1-skeleton of `equilateralHyperbolicTriangulation k hk` has hyperbolic
length `TauCeti.Hyperboloid.hyperbolicEquilateralSide (2 * π / k)`. -/
theorem equilateralHyperbolicTriangulation_edgeLength (k : ℕ) (hk : 7 ≤ k)
    {u v : (equilateralHyperbolicTriangulation k hk).vertices}
    (h : (equilateralHyperbolicTriangulation k hk).oneSkeleton.Adj u v) :
    (equilateralHyperbolicTriangulation k hk).hyperbolicEdgeLength u v =
      TauCeti.Hyperboloid.hyperbolicEquilateralSide (2 * π / k) := by
  let T := equilateralHyperbolicTriangulation k hk
  obtain ⟨huv, t, ht, hut, hvt⟩ := (T.oneSkeleton_adj_iff u v).mp h
  obtain ⟨w_e2, hw_e2⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
      ⟨hut, Finset.singleton_subset_iff.mpr hvt⟩), T.card_eq_three t ht,
      Finset.card_pair fun he ↦ huv (Subtype.ext he)])
  have hwm := hw_e2 ▸ Finset.mem_singleton_self w_e2
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hwm
  let w : T.vertices := ⟨w_e2, (T.mem_vertices_iff w_e2).mpr ⟨t, ht, hwm.1⟩⟩
  have huw : u ≠ w := fun he ↦ hwm.2.1 (congrArg Subtype.val he).symm
  have hvw : v ≠ w := fun he ↦ hwm.2.2 (congrArg Subtype.val he).symm; let θ : ℝ := 2 * π / k
  have hθ_pos : 0 < θ := div_pos (mul_pos zero_lt_two Real.pi_pos) (by positivity)
  have hθ_lt : θ < π / 3 := by
    have : (6 : ℝ) < k := by exact_mod_cast (by omega : 6 < k)
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) zero_lt_three]; nlinarith [Real.pi_pos]
  let hA {a b c : T.vertices} (ha : (a : E₂) ∈ t) (hb : (b : E₂) ∈ t) (hc : (c : E₂) ∈ t)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T.hyperbolicInteriorAngle a b c = θ :=
    equilateralHyperbolicTriangulation_interiorAngle k hk ht ha hb hc hab hac hbc
  have hα := hA hut hvt hwm.1 huv huw hvw; have hβ := hA hvt hwm.1 hut hvw huv.symm huw.symm
  have hγ := hA hwm.1 hut hvt huw.symm hvw.symm huv
  have hnc := (TauCeti.Hyperboloid.isNoncollinearTriple_iff_angle_mem_Ioo
    (T.hyperboloidPoint u) (T.hyperboloidPoint v) (T.hyperboloidPoint w)).mpr
      ⟨(T.hyperboloidPoint_injective.ne huv).symm, (T.hyperboloidPoint_injective.ne huw).symm,
       by rw [← T.hyperbolicInteriorAngle_def, hα]; exact hθ_pos,
       by rw [← T.hyperbolicInteriorAngle_def, hα]; linarith [Real.pi_pos]⟩
  have hcos := TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_second_law_of_cosines hnc.rot.rot
  rw [T.hyperboloidDist_hyperboloidPoint u v, ← T.hyperbolicInteriorAngle_def u v w,
    ← T.hyperbolicInteriorAngle_def v w u, ← T.hyperbolicInteriorAngle_def w u v,
    hα, hβ, hγ] at hcos
  have hcos_lt : Real.cos θ < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  have hcos_gt : 1 / 2 < Real.cos θ := Real.cos_pi_div_three ▸ Real.strictAntiOn_cos
    ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_lt
  exact Real.cosh_injOn (T.hyperbolicEdgeLength_nonneg u v)
    (TauCeti.Hyperboloid.hyperbolicEquilateralSide_pos ⟨hθ_pos, hθ_lt⟩).le <| by
      rw [hcos, TauCeti.Hyperboloid.hyperbolicEquilateralSide_def,
        show (2 * π / (k : ℝ)) = θ from rfl,
        Real.cosh_arcosh ((one_le_div (by linarith)).mpr (by linarith)),
        show Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 by rw [← sq, Real.sin_sq]]
      field_simp [show (1 : ℝ) - Real.cos θ ≠ 0 by linarith,
        show (1 : ℝ) - Real.cos θ ^ 2 ≠ 0 by nlinarith]; ring

end HyperbolicGeometry
