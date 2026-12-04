module

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import Mathlib.Geometry.Euclidean.Altitude

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Triangle Altitudes and Regular Midpoint Subdivision

This module develops metric altitude identities and regular four-triangle midpoint (red)
refinement for nondegenerate planar triangles `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`:

1. **Planar triangle altitudes and minimum altitude**: exact identity
   `T.height i = 2 * triArea T / edgeLength T i` connecting `Affine.Simplex.height` to unsigned
   Lebesgue area `triArea` and opposite edge length `edgeLength`, the altitude-foot displacement
   `T.altitudeFoot i - T.points i = T.height i • edgeOutwardNormal T i`, barycentric gradient norm
   `‖affineGrad (barycentricCoord T i)‖ = (T.height i)⁻¹`, and the minimum element altitude
   `minTriHeight T > 0`.
2. **Homothety scaling, corner subtriangles, medial triangle, and 4-child subdivision**:
   homothety transformation laws for signed/unsigned area, orientation, edge lengths, altitudes,
   and `minTriHeight`; the three vertex-centered homothetic corner subtriangles `cornerTriangle T i`
   connected to `midpoint` and `crFaceBarycenter`; identification of `T.medial` with the
   centroid-centered homothety of ratio `-1 / 2`; and the unified four-child family
   `midpointChild T : Fin 4 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
3. **Closed-simplex partition and Bochner integral conservation**: barycentric characterizations of
   `(cornerTriangle T i).closedSimplex` and `T.medial.closedSimplex`, exact union covering
   `⋃ s : Fin 4, (midpointChild T s).closedSimplex = T.closedSimplex`, pairwise disjointness of
   open subtriangles, pairwise Lebesgue `AEDisjoint`ness of closed subtriangles, and exact finite
   additivity of Bochner set integrals over the four midpoint children.
4. **Iterated `m`-level midpoint refinement and reference-triangle benchmarks**: recursive `m`-level
   subdivision `iterMidpointChild T m` with geometric scaling `4⁻ᵐ` for area and `2⁻ᵐ` for edge
   lengths and altitudes, `m`-level closed-simplex covering and integral conservation, and explicit
   evaluations on `refTriangle2D`.

## Main declarations

* `FiniteElement.barycentricCoord_altitudeFoot_self`, `FiniteElement.altitudeFoot_sub_point_eq`,
  `FiniteElement.triHeight_eq_two_mul_triArea_div_edgeLength`,
  `FiniteElement.edgeLength_mul_triHeight`,
  `FiniteElement.triArea_eq_half_edgeLength_mul_triHeight`,
  `FiniteElement.norm_affineGrad_barycentricCoord_eq_inv_triHeight`, `FiniteElement.minTriHeight`,
  `FiniteElement.minTriHeight_pos`, `FiniteElement.minTriHeight_le_height`,
  `FiniteElement.le_minTriHeight_iff`,
  `FiniteElement.norm_affineGrad_barycentricCoord_le_inv_minTriHeight`.
* `FiniteElement.cornerTriangle`, `FiniteElement.cornerTriangle_points`,
  `FiniteElement.cornerTriangle_points_self`, `FiniteElement.cornerTriangle_points_of_ne`,
  `FiniteElement.triSignedArea_cornerTriangle`, `FiniteElement.triArea_cornerTriangle`,
  `FiniteElement.isPositivelyOriented_cornerTriangle_iff`,
  `FiniteElement.edgeLength_cornerTriangle`, `FiniteElement.triHeight_cornerTriangle`,
  `FiniteElement.minTriHeight_cornerTriangle`, `FiniteElement.medial_eq_map_homothety`,
  `FiniteElement.triSignedArea_medial`, `FiniteElement.triArea_medial`,
  `FiniteElement.isPositivelyOriented_medial_iff`, `FiniteElement.edgeLength_medial`,
  `FiniteElement.triHeight_medial`, `FiniteElement.minTriHeight_medial`,
  `FiniteElement.midpointChild`, `FiniteElement.sum_triArea_midpointChild`.
* `FiniteElement.barycentricCoord_cornerTriangle_self`,
  `FiniteElement.barycentricCoord_cornerTriangle_of_ne`, `FiniteElement.barycentricCoord_medial`,
  `FiniteElement.mem_cornerTriangle_closedSimplex_iff`,
  `FiniteElement.mem_medial_closedSimplex_iff`, `FiniteElement.midpointChild_closedSimplex_subset`,
  `FiniteElement.iUnion_midpointChild_closedSimplex`,
  `FiniteElement.pairwise_disjoint_midpointChild_openSimplex`,
  `FiniteElement.pairwise_aeDisjoint_midpointChild_closedSimplex`,
  `FiniteElement.sum_setIntegral_midpointChild_closedSimplex`.
* `FiniteElement.iterMidpointChild`, `FiniteElement.triArea_iterMidpointChild`,
  `FiniteElement.triHeight_iterMidpointChild`, `FiniteElement.minTriHeight_iterMidpointChild`,
  `FiniteElement.iUnion_iterMidpointChild_closedSimplex`,
  `FiniteElement.sum_setIntegral_iterMidpointChild_closedSimplex`,
  `FiniteElement.minTriHeight_refTriangle2D`,
  `FiniteElement.minTriHeight_iterMidpointChild_refTriangle2D`.
-/

public section

namespace FiniteElement

open Finset Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-! ### 1. Planar Triangle Altitudes and Minimum Altitude -/

section PlanarAltitude

/-- The `i`-th barycentric coordinate of a Euclidean `d`-simplex (`d ≥ 1`) vanishes at the
orthogonal projection `T.altitudeFoot i` of vertex `i` onto the opposite facet. -/
@[simp, grind =]
theorem barycentricCoord_altitudeFoot_self {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    barycentricCoord T i (T.altitudeFoot i) = 0 := by
  have hle : affineSpan ℝ (T.points '' ({i}ᶜ : Set (Fin (d + 1)))) ≤
      (AffineSubspace.mk' (0 : ℝ) ⊥).comap (barycentricCoord T i) := by
    rw [affineSpan_le]
    rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hj (by simpa using h.symm)
    simp [AffineSubspace.mem_mk', hij]
  have hmem := hle (T.altitudeFoot_mem_affineSpan_image_compl i)
  simpa [AffineSubspace.mem_mk'] using hmem

private lemma expand_edgeOutwardNormal_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u = ⟪u, edgeOutwardNormal T i⟫_ℝ • edgeOutwardNormal T i +
      ⟪u, edgeUnitTangent T i⟫_ℝ • edgeUnitTangent T i := by
  have hsq : edgeOutwardNormal T i 0 ^ 2 + edgeOutwardNormal T i 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (norm_edgeOutwardNormal T i)
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    exact h
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, edgeUnitTangent_def,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  fin_cases j
  · change u 0 =
        (edgeOutwardNormal T i 0 * u 0 + edgeOutwardNormal T i 1 * u 1) * edgeOutwardNormal T i 0 +
          (-edgeOutwardNormal T i 1 * u 0 + edgeOutwardNormal T i 0 * u 1) *
            (-edgeOutwardNormal T i 1)
    linear_combination -u 0 * hsq
  · change u 1 =
        (edgeOutwardNormal T i 0 * u 0 + edgeOutwardNormal T i 1 * u 1) * edgeOutwardNormal T i 1 +
          (-edgeOutwardNormal T i 1 * u 0 + edgeOutwardNormal T i 0 * u 1) *
            edgeOutwardNormal T i 0
    linear_combination -u 1 * hsq

private lemma altitudeFoot_sub_point_eq_div_smul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    T.altitudeFoot i - T.points i =
      (2 * triArea T / edgeLength T i) • edgeOutwardNormal T i := by
  have hi_start : i ≠ finRotate 3 i := by fin_cases i <;> decide
  have hi_end : i ≠ finRotate 3 (finRotate 3 i) := by fin_cases i <;> decide
  have horth_start :
      ⟪edgeStart T i - T.altitudeFoot i, T.points i - T.altitudeFoot i⟫_ℝ = 0 := by
    simpa only [edgeStart_def, vsub_eq_sub] using
      T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hi_start
  have horth_end :
      ⟪edgeEnd T i - T.altitudeFoot i, T.points i - T.altitudeFoot i⟫_ℝ = 0 := by
    simpa only [edgeEnd_def, vsub_eq_sub] using
      T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hi_end
  have horth_edge :
      ⟪edgeEnd T i - edgeStart T i, T.altitudeFoot i - T.points i⟫_ℝ = 0 := by
    have hdiff : edgeEnd T i - edgeStart T i =
        (edgeEnd T i - T.altitudeFoot i) - (edgeStart T i - T.altitudeFoot i) := by abel
    have hneg : T.altitudeFoot i - T.points i = -(T.points i - T.altitudeFoot i) := by abel
    rw [hdiff, hneg, inner_neg_right, inner_sub_left, horth_end, horth_start, sub_zero, neg_zero]
  have horth_tan :
      ⟪T.altitudeFoot i - T.points i, edgeUnitTangent T i⟫_ℝ = 0 := by
    have htan : edgeUnitTangent T i =
        (triOrientation T / edgeLength T i) • (edgeEnd T i - edgeStart T i) := by
      have h1 := congrArg ((edgeLength T i)⁻¹ • ·) (edgeLength_smul_edgeUnitTangent T i)
      rw [smul_smul, inv_mul_cancel₀ (edgeLength_ne_zero T i), one_smul, smul_smul,
        mul_comm, ← div_eq_mul_inv] at h1
      exact h1
    rw [htan, real_inner_smul_right, real_inner_comm, horth_edge, mul_zero]
  have hnorm_inner :
      ⟪T.altitudeFoot i - T.points i, edgeOutwardNormal T i⟫_ℝ =
        2 * triArea T / edgeLength T i := by
    have hgrad := inner_affineGrad_sub (barycentricCoord T i) (T.points i) (T.altitudeFoot i)
    simp only [barycentricCoord_altitudeFoot_self, barycentricCoord_apply_vertex, ↓reduceIte,
      zero_sub, affineGrad_barycentricCoord_eq, real_inner_smul_left] at hgrad
    rw [real_inner_comm _ (edgeOutwardNormal T i)] at hgrad
    have hlen : edgeLength T i ≠ 0 := edgeLength_ne_zero T i
    have harea : triArea T ≠ 0 := triArea_ne_zero T
    field_simp [hlen, harea] at hgrad ⊢
    linarith
  conv_lhs => rw [expand_edgeOutwardNormal_edgeUnitTangent T i (T.altitudeFoot i - T.points i)]
  rw [hnorm_inner, horth_tan, zero_smul, add_zero]

/-- **Planar triangle altitude-area formula**: for every nondegenerate planar triangle `T` and
vertex `i : Fin 3`, the Euclidean altitude `T.height i` equals `2 * triArea T / edgeLength T i`. -/
theorem triHeight_eq_two_mul_triArea_div_edgeLength
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    T.height i = 2 * triArea T / edgeLength T i := by
  have hdisp := congrArg (‖·‖) (altitudeFoot_sub_point_eq_div_smul T i)
  have hpos : 0 < 2 * triArea T / edgeLength T i :=
    div_pos (mul_pos zero_lt_two (triArea_pos T)) (edgeLength_pos T i)
  rw [norm_sub_rev, ← dist_eq_norm, norm_smul, Real.norm_of_nonneg hpos.le,
    norm_edgeOutwardNormal, mul_one] at hdisp
  exact hdisp

/-- Displacement from vertex `i` to its opposite-edge orthogonal projection `T.altitudeFoot i` in
terms of `T.height i` and `edgeOutwardNormal T i`. -/
theorem altitudeFoot_sub_point_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    T.altitudeFoot i - T.points i = T.height i • edgeOutwardNormal T i := by
  rw [triHeight_eq_two_mul_triArea_div_edgeLength, altitudeFoot_sub_point_eq_div_smul]

/-- Base-times-height identity `edgeLength T i * T.height i = 2 * triArea T` on any planar
triangle `T`. -/
theorem edgeLength_mul_triHeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength T i * T.height i = 2 * triArea T := by
  rw [triHeight_eq_two_mul_triArea_div_edgeLength, mul_div_cancel₀ _ (edgeLength_ne_zero T i)]

/-- Classical area formula `triArea T = edgeLength T i * T.height i / 2` on any planar triangle
`T`. -/
theorem triArea_eq_half_edgeLength_mul_triHeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triArea T = edgeLength T i * T.height i / 2 := by
  rw [edgeLength_mul_triHeight, mul_div_cancel_left₀ _ two_ne_zero]

/-- The Euclidean norm of the `i`-th barycentric gradient on a planar triangle equals the
reciprocal of the `i`-th altitude `T.height i`. -/
theorem norm_affineGrad_barycentricCoord_eq_inv_triHeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖affineGrad (barycentricCoord T i)‖ = (T.height i)⁻¹ := by
  have hpos : 0 ≤ edgeLength T i / (2 * triArea T) :=
    div_nonneg (edgeLength_pos T i).le (mul_pos zero_lt_two (triArea_pos T)).le
  rw [affineGrad_barycentricCoord_eq, norm_smul, norm_neg, Real.norm_of_nonneg hpos,
    norm_edgeOutwardNormal, mul_one, triHeight_eq_two_mul_triArea_div_edgeLength, inv_div]

/-- Minimum altitude `min_{i ∈ Fin 3} T.height i` of a planar triangle `T`. -/
noncomputable def minTriHeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty T.height

theorem minTriHeight_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    minTriHeight T = Finset.univ.inf' Finset.univ_nonempty T.height := by rfl

/-- Every nondegenerate planar triangle has strictly positive minimum altitude. -/
theorem minTriHeight_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < minTriHeight T :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ T.height_pos i

theorem minTriHeight_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    minTriHeight T ≠ 0 := (minTriHeight_pos T).ne'

/-- `minTriHeight T` bounds each of the three altitudes `T.height i` from below. -/
theorem minTriHeight_le_height (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    minTriHeight T ≤ T.height i :=
  Finset.inf'_le T.height (Finset.mem_univ i)

@[simp, grind =]
theorem le_minTriHeight_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {c : ℝ} :
    c ≤ minTriHeight T ↔ ∀ i : Fin 3, c ≤ T.height i := by
  rw [minTriHeight_def, Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Uniform inverse-altitude bound `‖∇λ_i‖ ≤ (minTriHeight T)⁻¹` on any planar triangle `T`. -/
theorem norm_affineGrad_barycentricCoord_le_inv_minTriHeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖affineGrad (barycentricCoord T i)‖ ≤ (minTriHeight T)⁻¹ := by
  rw [norm_affineGrad_barycentricCoord_eq_inv_triHeight]
  exact inv_anti₀ (minTriHeight_pos T) (minTriHeight_le_height T i)

end PlanarAltitude

/-! ### 2. Homothety Scaling and Regular 4-Triangle Midpoint Subdivision -/

section MidpointSubdivision

private lemma homothety_sub_homothety (x₀ p q : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    AffineMap.homothety x₀ c p - AffineMap.homothety x₀ c q = c • (p - q) := by
  simp only [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]
  rw [add_sub_add_right_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]

/-- Mapping a planar triangle by a nonzero homothety of ratio `c` scales `triSignedArea` by
`c ^ 2`. -/
theorem triSignedArea_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) :
    triSignedArea (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)) =
      c ^ 2 * triSignedArea T := by
  set T' := T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)
  have hlin : T'.coordLinear = c • T.coordLinear := by
    ext α j
    simp only [Affine.Simplex.coordLinear_apply, LinearMap.smul_apply, T',
      Affine.Simplex.map_points, Function.comp_apply, homothety_sub_homothety, smul_comm _ c,
      ← Finset.smul_sum]
  rw [triSignedArea_def, Affine.Simplex.orientationDet_def, hlin, LinearMap.det_smul,
    finrank_euclideanSpace_fin, ← Affine.Simplex.orientationDet_def, mul_div_assoc,
    ← triSignedArea_def]

/-- Mapping a planar triangle by a nonzero homothety of ratio `c` scales `triArea` by `c ^ 2`. -/
theorem triArea_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) :
    triArea (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)) =
      c ^ 2 * triArea T := by
  rw [triArea_eq_abs_triSignedArea, triSignedArea_map_homothety T x₀ hc, abs_mul,
    abs_of_nonneg (sq_nonneg c), ← triArea_eq_abs_triSignedArea]

/-- In dimension two, every nonzero homothety (of positive or negative ratio `c ≠ 0`) preserves
positive orientation of planar triangles since `c ^ 2 > 0`. -/
theorem isPositivelyOriented_map_homothety_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) :
    (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).IsPositivelyOriented ↔
      T.IsPositivelyOriented := by
  rw [← triSignedArea_pos_iff, triSignedArea_map_homothety T x₀ hc,
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc), triSignedArea_pos_iff]

/-- Mapping a planar triangle by a nonzero homothety of ratio `c` scales each `edgeLength` by
`|c|`. -/
theorem edgeLength_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) (k : Fin 3) :
    edgeLength (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)) k =
      |c| * edgeLength T k := by
  rw [edgeLength_def, edgeEnd_def, edgeStart_def, Affine.Simplex.map_points, Function.comp_apply,
    Function.comp_apply, homothety_sub_homothety, norm_smul, Real.norm_eq_abs, ← edgeEnd_def,
    ← edgeStart_def, ← edgeLength_def]

/-- Mapping a planar triangle by a nonzero homothety of ratio `c` scales each altitude `height k`
by `|c|`. -/
theorem triHeight_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) (k : Fin 3) :
    (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).height k =
      |c| * T.height k := by
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hlen : edgeLength T k ≠ 0 := edgeLength_ne_zero T k
  rw [triHeight_eq_two_mul_triArea_div_edgeLength, triArea_map_homothety T x₀ hc,
    edgeLength_map_homothety T x₀ hc k, triHeight_eq_two_mul_triArea_div_edgeLength, ← sq_abs c]
  field_simp [habs, hlen]

/-- Mapping a planar triangle by a nonzero homothety of ratio `c` scales `minTriHeight` by `|c|`. -/
theorem minTriHeight_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) :
    minTriHeight (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)) =
      |c| * minTriHeight T := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty T.height
    calc minTriHeight (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc))
        ≤ (T.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).height i :=
          minTriHeight_le_height _ i
      _ = |c| * T.height i := triHeight_map_homothety T x₀ hc i
      _ = |c| * minTriHeight T := by rw [← hi, minTriHeight_def]
  · rw [le_minTriHeight_iff]
    intro i
    rw [triHeight_map_homothety T x₀ hc i]
    exact mul_le_mul_of_nonneg_left (minTriHeight_le_height T i) (abs_nonneg c)

/-- The `i`-th corner subtriangle of `T`, obtained by the homothety of ratio `1 / 2` centered at
vertex `T.points i`. -/
noncomputable def cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.map (AffineMap.homothety (T.points i) (1 / 2 : ℝ))
    (AffineMap.homothety_injective (T.points i) (by norm_num))

theorem cornerTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    cornerTriangle T i =
      T.map (AffineMap.homothety (T.points i) (1 / 2 : ℝ))
        (AffineMap.homothety_injective (T.points i) (by norm_num)) := by rfl

/-- The `j`-th vertex of `cornerTriangle T i` is `midpoint ℝ (T.points i) (T.points j)`. -/
@[grind =]
theorem cornerTriangle_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) :
    (cornerTriangle T i).points j = midpoint ℝ (T.points i) (T.points j) := by
  rw [cornerTriangle_def, Affine.Simplex.map_points, Function.comp_apply,
    AffineMap.homothety_apply, midpoint_eq_smul_add, vadd_eq_add, vsub_eq_sub]
  ext c
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, invOf_eq_inv, smul_eq_mul]
  ring

@[simp, grind =]
theorem cornerTriangle_points_self (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cornerTriangle T i).points i = T.points i := by
  rw [cornerTriangle_points, midpoint_self]

/-- For distinct vertices `i ≠ j` of `T`, the edge midpoint `midpoint ℝ (T.points i) (T.points j)`
coincides with the Crouzeix–Raviart face barycenter `crFaceBarycenter T (-(i + j))` opposite the
remaining vertex `-(i + j)`. -/
theorem crFaceBarycenter_eq_midpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) :
    crFaceBarycenter T (-(i + j)) = midpoint ℝ (T.points i) (T.points j) := by
  rw [crFaceBarycenter_eq_sum, midpoint_eq_smul_add]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (2 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), invOf_eq_inv]; rfl
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (1 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), invOf_eq_inv]; rfl
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (2 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (2 : Fin 3) = {1, 0} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 0), invOf_eq_inv]; rfl
  · exact absurd rfl hij
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (0 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), invOf_eq_inv]; rfl
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (1 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide,
      Finset.sum_pair (by decide : (2 : Fin 3) ≠ 0), invOf_eq_inv]; rfl
  · change (2 : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase (0 : Fin 3), T.points k = _
    rw [show Finset.univ.erase (0 : Fin 3) = {2, 1} by decide,
      Finset.sum_pair (by decide : (2 : Fin 3) ≠ 1), invOf_eq_inv]; rfl
  · exact absurd rfl hij

/-- For `j ≠ i`, the `j`-th vertex of `cornerTriangle T i` is the midpoint
`midpoint ℝ (T.points i) (T.points j)` and equals `crFaceBarycenter T (-(i + j))`. -/
theorem cornerTriangle_points_of_ne (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (h : j ≠ i) :
    (cornerTriangle T i).points j = crFaceBarycenter T (-(i + j)) := by
  rw [cornerTriangle_points, crFaceBarycenter_eq_midpoint T h.symm]

@[simp, grind =]
theorem triSignedArea_cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : triSignedArea (cornerTriangle T i) = triSignedArea T / 4 := by
  rw [cornerTriangle_def, triSignedArea_map_homothety T (T.points i) (by norm_num)]
  ring

@[simp, grind =]
theorem triArea_cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : triArea (cornerTriangle T i) = triArea T / 4 := by
  rw [cornerTriangle_def, triArea_map_homothety T (T.points i) (by norm_num)]
  ring

/-- Every corner subtriangle preserves the orientation of `T`. -/
@[grind =]
theorem isPositivelyOriented_cornerTriangle_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (cornerTriangle T i).IsPositivelyOriented ↔ T.IsPositivelyOriented := by
  rw [cornerTriangle_def]
  exact isPositivelyOriented_map_homothety_iff T (T.points i) (by norm_num)

@[simp, grind =]
theorem edgeLength_cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i k : Fin 3) : edgeLength (cornerTriangle T i) k = edgeLength T k / 2 := by
  rw [cornerTriangle_def, edgeLength_map_homothety T (T.points i) (by norm_num) k]
  norm_num [div_eq_inv_mul]

@[simp, grind =]
theorem triHeight_cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i k : Fin 3) : (cornerTriangle T i).height k = T.height k / 2 := by
  rw [cornerTriangle_def, triHeight_map_homothety T (T.points i) (by norm_num) k]
  norm_num [div_eq_inv_mul]

@[simp, grind =]
theorem minTriHeight_cornerTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : minTriHeight (cornerTriangle T i) = minTriHeight T / 2 := by
  rw [cornerTriangle_def, minTriHeight_map_homothety T (T.points i) (by norm_num)]
  norm_num [div_eq_inv_mul]

/-- The medial triangle `T.medial` of a planar triangle `T` coincides with the image of `T` under
the homothety of ratio `-1 / 2` centered at `T.centroid`. -/
theorem medial_eq_map_homothety (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.medial = T.map (AffineMap.homothety T.centroid (-1 / 2 : ℝ))
      (AffineMap.homothety_injective T.centroid (by norm_num)) := by
  ext i c
  simp only [Affine.Simplex.medial_points,
    Affine.Simplex.faceOppositeCentroid_eq_smul_vsub_vadd_point, Affine.Simplex.map_points,
    Function.comp_apply, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Nat.cast_ofNat]
  ring

@[simp, grind =]
theorem triSignedArea_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSignedArea T.medial = triSignedArea T / 4 := by
  rw [medial_eq_map_homothety, triSignedArea_map_homothety T T.centroid (by norm_num)]
  ring

@[simp, grind =]
theorem triArea_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triArea T.medial = triArea T / 4 := by
  rw [medial_eq_map_homothety, triArea_map_homothety T T.centroid (by norm_num)]
  ring

/-- The medial triangle `T.medial` of a planar triangle preserves the orientation of `T`. -/
@[grind =]
theorem isPositivelyOriented_medial_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.medial.IsPositivelyOriented ↔ T.IsPositivelyOriented := by
  rw [medial_eq_map_homothety]
  exact isPositivelyOriented_map_homothety_iff T T.centroid (by norm_num)

@[simp, grind =]
theorem edgeLength_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    edgeLength T.medial k = edgeLength T k / 2 := by
  rw [medial_eq_map_homothety, edgeLength_map_homothety T T.centroid (by norm_num) k]
  norm_num [div_eq_inv_mul]

/-- Each altitude of the medial triangle `T.medial` equals half the corresponding altitude of `T`.
-/
theorem triHeight_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    T.medial.height k = T.height k / 2 := by
  rw [medial_eq_map_homothety, triHeight_map_homothety T T.centroid (by norm_num) k]
  norm_num [div_eq_inv_mul]

@[simp, grind =]
theorem minTriHeight_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    minTriHeight T.medial = minTriHeight T / 2 := by
  rw [medial_eq_map_homothety, minTriHeight_map_homothety T T.centroid (by norm_num)]
  norm_num [div_eq_inv_mul]

/-- The four congruent subtriangles of regular midpoint (Freudenthal–Bey red) refinement of `T`:
indices `0, 1, 2` are the corner subtriangles `cornerTriangle T i`, and index `3` is `T.medial`. -/
noncomputable def midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Fin 4) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  if h : s.1 < 3 then cornerTriangle T ⟨s.1, h⟩ else T.medial

theorem midpointChild_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 4) :
    midpointChild T s = if h : s.1 < 3 then cornerTriangle T ⟨s.1, h⟩ else T.medial := by rfl

@[simp, grind =]
theorem midpointChild_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    midpointChild T 0 = cornerTriangle T 0 := by rfl

@[simp, grind =]
theorem midpointChild_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    midpointChild T 1 = cornerTriangle T 1 := by rfl

@[simp, grind =]
theorem midpointChild_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    midpointChild T 2 = cornerTriangle T 2 := by rfl

@[simp, grind =]
theorem midpointChild_three (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    midpointChild T 3 = T.medial := by rfl

@[simp, grind =]
theorem midpointChild_castSucc (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    midpointChild T i.castSucc = cornerTriangle T i := by
  simp [midpointChild_def, i.isLt]

@[simp, grind =]
theorem triSignedArea_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Fin 4) : triSignedArea (midpointChild T s) = triSignedArea T / 4 := by
  fin_cases s <;> simp

@[simp, grind =]
theorem triArea_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 4) :
    triArea (midpointChild T s) = triArea T / 4 := by
  fin_cases s <;> simp

/-- Every midpoint child preserves the orientation of `T`. -/
@[grind =]
theorem isPositivelyOriented_midpointChild_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 4) :
    (midpointChild T s).IsPositivelyOriented ↔ T.IsPositivelyOriented := by
  fin_cases s
  · exact isPositivelyOriented_cornerTriangle_iff T 0
  · exact isPositivelyOriented_cornerTriangle_iff T 1
  · exact isPositivelyOriented_cornerTriangle_iff T 2
  · exact isPositivelyOriented_medial_iff T

/-- Area conservation across the four midpoint children:
`∑ s : Fin 4, triArea (midpointChild T s) = triArea T`. -/
theorem sum_triArea_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ s : Fin 4, triArea (midpointChild T s) = triArea T := by
  simp only [triArea_midpointChild, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

@[simp, grind =]
theorem edgeLength_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Fin 4) (k : Fin 3) : edgeLength (midpointChild T s) k = edgeLength T k / 2 := by
  fin_cases s <;> simp

@[simp, grind =]
theorem triHeight_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Fin 4) (k : Fin 3) : (midpointChild T s).height k = T.height k / 2 := by
  fin_cases s <;> simp [triHeight_medial]

@[simp, grind =]
theorem minTriHeight_midpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Fin 4) : minTriHeight (midpointChild T s) = minTriHeight T / 2 := by
  fin_cases s <;> simp

end MidpointSubdivision

/-! ### 3. Closed-Simplex Partition and Bochner Integral Conservation -/

section SimplexPartition

private lemma affineMap_eq_of_apply_points
    (S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h : ∀ k : Fin 3, f (S.points k) = g (S.points k)) : f = g := by
  ext x
  have hx := (simplexAffineBasis S).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis S).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis S)
    (fun k ↦ (simplexAffineBasis S).coord k x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis S)
    (fun k ↦ (simplexAffineBasis S).coord k x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, simplexAffineBasis_apply]
  congr 1; ext k; rw [h k]

private lemma barycentricCoord_apply_midpoint
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (r i j : Fin 3) :
    barycentricCoord T r (midpoint ℝ (T.points i) (T.points j)) =
      ((if r = i then 1 else 0) + (if r = j then 1 else 0)) / 2 := by
  rw [AffineMap.map_midpoint, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex,
    midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  ring

/-- The `i`-th barycentric coordinate of `cornerTriangle T i` is `2 * barycentricCoord T i x - 1`.
-/
@[simp, grind =]
theorem barycentricCoord_cornerTriangle_self
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barycentricCoord (cornerTriangle T i) i x = 2 * barycentricCoord T i x - 1 := by
  have heq : barycentricCoord (cornerTriangle T i) i =
      (2 : ℝ) • barycentricCoord T i -
        AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
    refine affineMap_eq_of_apply_points (cornerTriangle T i) fun k ↦ ?_
    rw [barycentricCoord_apply_vertex]
    simp only [FunLike.coe_sub, FunLike.coe_smul, AffineMap.const_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, cornerTriangle_points, barycentricCoord_apply_midpoint]
    by_cases hik : i = k
    · subst hik; simp; norm_num
    · simp [hik]
  simp [heq]

/-- For `j ≠ i`, the `j`-th barycentric coordinate of `cornerTriangle T i` is
`2 * barycentricCoord T j x`. -/
theorem barycentricCoord_cornerTriangle_of_ne
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i j : Fin 3} (h : j ≠ i)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barycentricCoord (cornerTriangle T i) j x = 2 * barycentricCoord T j x := by
  have heq : barycentricCoord (cornerTriangle T i) j = (2 : ℝ) • barycentricCoord T j := by
    refine affineMap_eq_of_apply_points (cornerTriangle T i) fun k ↦ ?_
    rw [barycentricCoord_apply_vertex]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cornerTriangle_points,
      barycentricCoord_apply_midpoint, h]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp [heq]

/-- The `i`-th barycentric coordinate of the medial triangle `T.medial` equals
`1 - 2 * barycentricCoord T i x`. -/
@[simp, grind =]
theorem barycentricCoord_medial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barycentricCoord T.medial i x = 1 - 2 * barycentricCoord T i x := by
  rw [← crBasis_eq_medial_barycentricCoord T i, crBasis_apply]
  norm_num

/-- Barycentric characterization of `(cornerTriangle T i).closedSimplex`: a point `x` belongs to the
`i`-th corner subtriangle iff `x ∈ T.closedSimplex` and `1 / 2 ≤ barycentricCoord T i x`. -/
theorem mem_cornerTriangle_closedSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (cornerTriangle T i).closedSimplex ↔
      x ∈ T.closedSimplex ∧ 1 / 2 ≤ barycentricCoord T i x := by
  rw [mem_closedSimplex_iff_barycentricCoord_nonneg, mem_closedSimplex_iff_barycentricCoord_nonneg]
  constructor
  · intro h
    have hi : 1 / 2 ≤ barycentricCoord T i x := by
      have h1 := h i
      rw [barycentricCoord_cornerTriangle_self] at h1
      linarith
    refine ⟨fun j ↦ ?_, hi⟩
    by_cases hji : j = i
    · subst hji; linarith
    · have hj := h j
      rw [barycentricCoord_cornerTriangle_of_ne T hji] at hj
      linarith
  · rintro ⟨hT, hi⟩ j
    by_cases hji : j = i
    · subst hji
      rw [barycentricCoord_cornerTriangle_self]
      linarith
    · rw [barycentricCoord_cornerTriangle_of_ne T hji]
      linarith [hT j]

/-- Barycentric characterization of `T.medial.closedSimplex`: a point `x` belongs to the closed
medial triangle iff `barycentricCoord T i x ≤ 1 / 2` for all `i : Fin 3`. -/
theorem mem_medial_closedSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.medial.closedSimplex ↔ ∀ i : Fin 3, barycentricCoord T i x ≤ 1 / 2 := by
  rw [mem_closedSimplex_iff_barycentricCoord_nonneg]
  refine forall_congr' fun i ↦ ?_
  rw [barycentricCoord_medial]
  constructor <;> intro h <;> linarith

private lemma mem_cornerTriangle_openSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (cornerTriangle T i).openSimplex ↔
      x ∈ T.openSimplex ∧ 1 / 2 < barycentricCoord T i x := by
  rw [mem_openSimplex_iff_barycentricCoord_pos, mem_openSimplex_iff_barycentricCoord_pos]
  constructor
  · intro h
    have hi : 1 / 2 < barycentricCoord T i x := by
      have h1 := h i
      rw [barycentricCoord_cornerTriangle_self] at h1
      linarith
    refine ⟨fun j ↦ ?_, hi⟩
    by_cases hji : j = i
    · subst hji; linarith
    · have hj := h j
      rw [barycentricCoord_cornerTriangle_of_ne T hji] at hj
      linarith
  · rintro ⟨hT, hi⟩ j
    by_cases hji : j = i
    · subst hji
      rw [barycentricCoord_cornerTriangle_self]
      linarith
    · rw [barycentricCoord_cornerTriangle_of_ne T hji]
      linarith [hT j]

private lemma mem_medial_openSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.medial.openSimplex ↔ ∀ i : Fin 3, barycentricCoord T i x < 1 / 2 := by
  rw [mem_openSimplex_iff_barycentricCoord_pos]
  refine forall_congr' fun i ↦ ?_
  rw [barycentricCoord_medial]
  constructor <;> intro h <;> linarith

/-- Every corner subtriangle's closed simplex is contained in `T.closedSimplex`. -/
theorem cornerTriangle_closedSimplex_subset
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (cornerTriangle T i).closedSimplex ⊆ T.closedSimplex :=
  fun _ hx ↦ ((mem_cornerTriangle_closedSimplex_iff T i).mp hx).1

/-- The closed medial triangle `T.medial.closedSimplex` is contained in `T.closedSimplex`. -/
theorem medial_closedSimplex_subset (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.medial.closedSimplex ⊆ T.closedSimplex := by
  intro x hx
  rw [mem_medial_closedSimplex_iff] at hx
  rw [mem_closedSimplex_iff_barycentricCoord_nonneg]
  have hsum := sum_barycentricCoord T x
  rw [Fin.sum_univ_three] at hsum
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hx 0, hx 1, hx 2]

/-- Every midpoint child's closed simplex is contained in `T.closedSimplex`. -/
theorem midpointChild_closedSimplex_subset
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 4) :
    (midpointChild T s).closedSimplex ⊆ T.closedSimplex := by
  fin_cases s
  · exact cornerTriangle_closedSimplex_subset T 0
  · exact cornerTriangle_closedSimplex_subset T 1
  · exact cornerTriangle_closedSimplex_subset T 2
  · exact medial_closedSimplex_subset T

/-- **Exact closed-simplex covering**: the union of the four closed midpoint subtriangles equals
`T.closedSimplex`. -/
theorem iUnion_midpointChild_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (⋃ s : Fin 4, (midpointChild T s).closedSimplex) = T.closedSimplex := by
  refine Subset.antisymm (iUnion_subset (midpointChild_closedSimplex_subset T)) fun x hx ↦ ?_
  by_cases h : ∃ i : Fin 3, 1 / 2 ≤ barycentricCoord T i x
  · obtain ⟨i, hi⟩ := h
    exact mem_iUnion.mpr ⟨i.castSucc, by
      rw [midpointChild_castSucc, mem_cornerTriangle_closedSimplex_iff]
      exact ⟨hx, hi⟩⟩
  · push Not at h
    exact mem_iUnion.mpr ⟨3, by
      rw [midpointChild_three, mem_medial_closedSimplex_iff]
      exact fun i ↦ (h i).le⟩

/-- The open interiors `(midpointChild T s).openSimplex` of the four midpoint children are
pairwise disjoint. -/
theorem pairwise_disjoint_midpointChild_openSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Pairwise (Function.onFun Disjoint (fun s : Fin 4 ↦ (midpointChild T s).openSimplex)) := by
  intro s₁ s₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hcorn_disj : ∀ {i j : Fin 3}, i ≠ j →
      x ∈ (cornerTriangle T i).openSimplex → x ∈ (cornerTriangle T j).openSimplex → False := by
    intro i j hij hi hj
    rw [mem_cornerTriangle_openSimplex_iff] at hi hj
    have hpos := (mem_openSimplex_iff_barycentricCoord_pos T).mp hi.1
    have hsum := sum_barycentricCoord T x
    rw [Fin.sum_univ_three] at hsum
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj;
          linarith [hi.2, hj.2, hpos 0, hpos 1, hpos 2])
  have hcorn_med : ∀ {i : Fin 3},
      x ∈ (cornerTriangle T i).openSimplex → x ∈ T.medial.openSimplex → False := by
    intro i hi hm
    linarith [((mem_cornerTriangle_openSimplex_iff T i).mp hi).2,
      (mem_medial_openSimplex_iff T).mp hm i]
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, midpointChild_zero, midpointChild_one,
      midpointChild_two, midpointChild_three] at hne hx₁ hx₂
  · exact hne rfl
  · exact hcorn_disj (by decide : (0 : Fin 3) ≠ 1) hx₁ hx₂
  · exact hcorn_disj (by decide : (0 : Fin 3) ≠ 2) hx₁ hx₂
  · exact hcorn_med hx₁ hx₂
  · exact hcorn_disj (by decide : (1 : Fin 3) ≠ 0) hx₁ hx₂
  · exact hne rfl
  · exact hcorn_disj (by decide : (1 : Fin 3) ≠ 2) hx₁ hx₂
  · exact hcorn_med hx₁ hx₂
  · exact hcorn_disj (by decide : (2 : Fin 3) ≠ 0) hx₁ hx₂
  · exact hcorn_disj (by decide : (2 : Fin 3) ≠ 1) hx₁ hx₂
  · exact hne rfl
  · exact hcorn_med hx₁ hx₂
  · exact hcorn_med hx₂ hx₁
  · exact hcorn_med hx₂ hx₁
  · exact hcorn_med hx₂ hx₁
  · exact hne rfl

private lemma volume_barycentricCoord_eq_half_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    volume {x : EuclideanSpace ℝ (Fin 2) | barycentricCoord T i x = 1 / 2} = 0 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (AffineSubspace.mk' (1 / 2 : ℝ) ⊥).comap (barycentricCoord T i)
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : T.points i ∈ H := htop ▸ AffineSubspace.mem_top _ _ _
    simp only [H, AffineSubspace.mem_comap, AffineSubspace.mem_mk', Submodule.mem_bot,
      vsub_eq_sub, sub_eq_zero, barycentricCoord_apply_vertex, ↓reduceIte] at hmem
    norm_num at hmem
  have hcoe : (H : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | barycentricCoord T i x = 1 / 2} := by
    ext x
    simp [H, AffineSubspace.mem_mk', sub_eq_zero]
  rw [← hcoe]
  exact Measure.addHaar_affineSubspace volume H hH_ne

/-- The closed simplices `(midpointChild T s).closedSimplex` of the four midpoint children are
pairwise `AEDisjoint` with respect to two-dimensional Lebesgue `volume`. -/
theorem pairwise_aeDisjoint_midpointChild_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Pairwise
      (Function.onFun (AEDisjoint volume) (fun s : Fin 4 ↦ (midpointChild T s).closedSimplex)) := by
  intro s₁ s₂ hne
  suffices ∃ i : Fin 3,
      (midpointChild T s₁).closedSimplex ∩ (midpointChild T s₂).closedSimplex ⊆
        {x : EuclideanSpace ℝ (Fin 2) | barycentricCoord T i x = 1 / 2} by
    obtain ⟨i, hsub⟩ := this
    exact measure_mono_null hsub (volume_barycentricCoord_eq_half_zero T i)
  have hcorn_corn : ∀ {i j : Fin 3}, i ≠ j →
      (cornerTriangle T i).closedSimplex ∩ (cornerTriangle T j).closedSimplex ⊆
        {x : EuclideanSpace ℝ (Fin 2) | barycentricCoord T i x = 1 / 2} := by
    intro i j hij x ⟨hxi, hxj⟩
    rw [mem_cornerTriangle_closedSimplex_iff] at hxi hxj
    have hnonneg := (mem_closedSimplex_iff_barycentricCoord_nonneg T).mp hxi.1
    have hsum := sum_barycentricCoord T x
    rw [Fin.sum_univ_three] at hsum
    change barycentricCoord T i x = 1 / 2
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxi hxj ⊢;
          linarith [hxi.2, hxj.2, hnonneg 0, hnonneg 1, hnonneg 2])
  have hcorn_med : ∀ (i : Fin 3),
      (cornerTriangle T i).closedSimplex ∩ T.medial.closedSimplex ⊆
        {x : EuclideanSpace ℝ (Fin 2) | barycentricCoord T i x = 1 / 2} := by
    intro i x ⟨hxi, hxm⟩
    exact le_antisymm ((mem_medial_closedSimplex_iff T).mp hxm i)
      ((mem_cornerTriangle_closedSimplex_iff T i).mp hxi).2
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, midpointChild_zero, midpointChild_one,
      midpointChild_two, midpointChild_three] at hne ⊢
  · exact (hne rfl).elim
  · exact ⟨0, hcorn_corn (by decide : (0 : Fin 3) ≠ 1)⟩
  · exact ⟨0, hcorn_corn (by decide : (0 : Fin 3) ≠ 2)⟩
  · exact ⟨0, hcorn_med 0⟩
  · exact ⟨1, hcorn_corn (by decide : (1 : Fin 3) ≠ 0)⟩
  · exact (hne rfl).elim
  · exact ⟨1, hcorn_corn (by decide : (1 : Fin 3) ≠ 2)⟩
  · exact ⟨1, hcorn_med 1⟩
  · exact ⟨2, hcorn_corn (by decide : (2 : Fin 3) ≠ 0)⟩
  · exact ⟨2, hcorn_corn (by decide : (2 : Fin 3) ≠ 1)⟩
  · exact (hne rfl).elim
  · exact ⟨2, hcorn_med 2⟩
  · exact ⟨0, Set.inter_comm _ _ ▸ hcorn_med 0⟩
  · exact ⟨1, Set.inter_comm _ _ ▸ hcorn_med 1⟩
  · exact ⟨2, Set.inter_comm _ _ ▸ hcorn_med 2⟩
  · exact (hne rfl).elim

/-- **Exact Bochner set-integral conservation across the four midpoint children**: for any real
normed space `E` and `IntegrableOn f T.closedSimplex`, the sum of `∫ x in child, f x` over `Fin 4`
equals `∫ x in T.closedSimplex, f x`. -/
theorem sum_setIntegral_midpointChild_closedSimplex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IntegrableOn f T.closedSimplex) :
    ∑ s : Fin 4, ∫ x in (midpointChild T s).closedSimplex, f x =
      ∫ x in T.closedSimplex, f x := by
  have hbiUnion : ∀ u : Finset (Fin 4),
      ∫ x in ⋃ s ∈ u, (midpointChild T s).closedSimplex, f x =
        ∑ s ∈ u, ∫ x in (midpointChild T s).closedSimplex, f x := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u hau ih =>
      rw [Finset.set_biUnion_insert, setIntegral_union₀, Finset.sum_insert hau, ih]
      · rw [AEDisjoint, Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff u.countable_toSet).mpr fun b hb ↦
          pairwise_aeDisjoint_midpointChild_closedSimplex T (ne_of_mem_of_not_mem hb hau).symm
      · exact (Finset.measurableSet_biUnion u fun b _ ↦
          (midpointChild T b).isClosed_closedSimplex.measurableSet).nullMeasurableSet
      · exact hf.mono_set (midpointChild_closedSimplex_subset T a)
      · exact hf.mono_set (iUnion₂_subset fun b _ ↦ midpointChild_closedSimplex_subset T b)
  rw [← hbiUnion Finset.univ]
  simp [iUnion_midpointChild_closedSimplex]

end SimplexPartition

/-! ### 4. Iterated `m`-Level Midpoint Refinement and Reference Triangle Witnesses -/

section IteratedRefinement

/-- Iterated `m`-level regular midpoint subtriangle of `T` indexed by a refinement path
`w : Fin m → Fin 4`. -/
noncomputable def iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (m : ℕ) → (Fin m → Fin 4) → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0, _ => T
  | m + 1, w => midpointChild (iterMidpointChild T m (fun j ↦ w j.castSucc)) (w (Fin.last m))

@[simp, grind =]
theorem iterMidpointChild_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : Fin 0 → Fin 4) : iterMidpointChild T 0 w = T := by rfl

@[simp, grind =]
theorem iterMidpointChild_succ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin (m + 1) → Fin 4) :
    iterMidpointChild T (m + 1) w =
      midpointChild (iterMidpointChild T m (fun j ↦ w j.castSucc)) (w (Fin.last m)) := by rfl

/-- One level of `iterMidpointChild` agrees with `midpointChild`. -/
theorem iterMidpointChild_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : Fin 1 → Fin 4) : iterMidpointChild T 1 w = midpointChild T (w 0) := by rfl

/-- Head-first unfolding of `iterMidpointChild`: subdividing `T` along `w 0` first and then
refining `m` times along `j ↦ w j.succ` produces `iterMidpointChild T (m + 1) w`. -/
theorem iterMidpointChild_succ_head (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin (m + 1) → Fin 4) :
    iterMidpointChild T (m + 1) w =
      iterMidpointChild (midpointChild T (w 0)) m (fun j ↦ w j.succ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterMidpointChild_succ, ih (fun j ↦ w j.castSucc), iterMidpointChild_succ]
    rfl

@[simp, grind =]
theorem triSignedArea_iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin m → Fin 4) :
    triSignedArea (iterMidpointChild T m w) = triSignedArea T / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterMidpointChild_succ, triSignedArea_midpointChild, ih, div_div, pow_succ]

@[simp, grind =]
theorem triArea_iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin m → Fin 4) :
    triArea (iterMidpointChild T m w) = triArea T / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterMidpointChild_succ, triArea_midpointChild, ih, div_div, pow_succ]

/-- Every `m`-level midpoint descendant preserves the orientation of `T`. -/
@[grind =]
theorem isPositivelyOriented_iterMidpointChild_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (w : Fin m → Fin 4) :
    (iterMidpointChild T m w).IsPositivelyOriented ↔ T.IsPositivelyOriented := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterMidpointChild_succ, isPositivelyOriented_midpointChild_iff, ih]

@[simp, grind =]
theorem edgeLength_iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin m → Fin 4) (k : Fin 3) :
    edgeLength (iterMidpointChild T m w) k = edgeLength T k / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterMidpointChild_succ, edgeLength_midpointChild, ih, div_div, pow_succ]

@[simp, grind =]
theorem triHeight_iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin m → Fin 4) (k : Fin 3) :
    (iterMidpointChild T m w).height k = T.height k / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterMidpointChild_succ, triHeight_midpointChild, ih, div_div, pow_succ]

@[simp, grind =]
theorem minTriHeight_iterMidpointChild (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (w : Fin m → Fin 4) :
    minTriHeight (iterMidpointChild T m w) = minTriHeight T / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterMidpointChild_succ, minTriHeight_midpointChild, ih, div_div, pow_succ]

/-- Every `m`-level midpoint descendant has closed simplex contained in `T.closedSimplex`. -/
theorem iterMidpointChild_closedSimplex_subset
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (w : Fin m → Fin 4) :
    (iterMidpointChild T m w).closedSimplex ⊆ T.closedSimplex := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    exact (midpointChild_closedSimplex_subset _ _).trans (ih _)

/-- Covering of `T.closedSimplex` by all `4 ^ m` level-`m` midpoint subtriangles. -/
theorem iUnion_iterMidpointChild_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    (⋃ w : Fin m → Fin 4, (iterMidpointChild T m w).closedSimplex) = T.closedSimplex := by
  induction m with
  | zero => simp [iUnion_const]
  | succ m ih =>
    let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 4)
    have hprod : (⋃ w : Fin (m + 1) → Fin 4, (iterMidpointChild T (m + 1) w).closedSimplex) =
        ⋃ u : Fin m → Fin 4, ⋃ s : Fin 4,
          (iterMidpointChild T (m + 1) (Fin.snoc u s)).closedSimplex := by
      rw [← e.surjective.iUnion_comp]
      ext x
      simp only [mem_iUnion, Prod.exists, e, Fin.snocEquiv_apply]
      exact ⟨fun ⟨s, u, h⟩ ↦ ⟨u, s, h⟩, fun ⟨u, s, h⟩ ↦ ⟨s, u, h⟩⟩
    rw [hprod]
    have hstep : ∀ u : Fin m → Fin 4,
        (⋃ s : Fin 4, (iterMidpointChild T (m + 1) (Fin.snoc u s)).closedSimplex) =
          (iterMidpointChild T m u).closedSimplex := by
      intro u
      have heq : ∀ s : Fin 4, iterMidpointChild T (m + 1) (Fin.snoc u s) =
          midpointChild (iterMidpointChild T m u) s := fun s ↦ by
        simp [Fin.snoc_castSucc]
      simp_rw [heq, iUnion_midpointChild_closedSimplex]
    simp_rw [hstep, ih]

/-- **Iterated `m`-level Bochner integral conservation**: summing `∫ x in child, f x` over all
`4 ^ m` paths `w : Fin m → Fin 4` recovers `∫ x in T.closedSimplex, f x`. -/
theorem sum_setIntegral_iterMidpointChild_closedSimplex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IntegrableOn f T.closedSimplex) :
    ∑ w : Fin m → Fin 4, ∫ x in (iterMidpointChild T m w).closedSimplex, f x =
      ∫ x in T.closedSimplex, f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 4)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e, Fin.snocEquiv_apply]
    have hstep : ∀ u : Fin m → Fin 4,
        ∑ s : Fin 4, ∫ x in (iterMidpointChild T (m + 1) (Fin.snoc u s)).closedSimplex, f x =
          ∫ x in (iterMidpointChild T m u).closedSimplex, f x := by
      intro u
      have heq : ∀ s : Fin 4, iterMidpointChild T (m + 1) (Fin.snoc u s) =
          midpointChild (iterMidpointChild T m u) s := fun s ↦ by
        simp [Fin.snoc_castSucc]
      simp_rw [heq]
      exact sum_setIntegral_midpointChild_closedSimplex (iterMidpointChild T m u)
        (hf.mono_set (iterMidpointChild_closedSimplex_subset T m u))
    simp_rw [hstep, ih]

/-- Signed area `1 / 2` of the 2D reference right triangle `refTriangle2D`. -/
@[simp, grind =]
theorem triSignedArea_refTriangle2D : triSignedArea refTriangle2D = 1 / 2 := by
  rw [triSignedArea_eq_coords]
  simp [refTriangle2D_points_zero, refTriangle2D_points_one, refTriangle2D_points_two]

/-- The 2D reference right triangle `refTriangle2D` is positively oriented. -/
theorem isPositivelyOriented_refTriangle2D : refTriangle2D.IsPositivelyOriented := by
  rw [← triSignedArea_pos_iff, triSignedArea_refTriangle2D]; norm_num

/-- Unsigned Lebesgue area `1 / 2` of `refTriangle2D`. -/
@[simp, grind =]
theorem triArea_refTriangle2D : triArea refTriangle2D = 1 / 2 := by
  rw [triArea_eq_abs_triSignedArea, triSignedArea_refTriangle2D]; norm_num

/-- Edge lengths `(√2, 1, 1)` of `refTriangle2D`. -/
theorem edgeLength_refTriangle2D :
    edgeLength refTriangle2D 0 = Real.sqrt 2 ∧
      edgeLength refTriangle2D 1 = 1 ∧
      edgeLength refTriangle2D 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeLength_def, edgeEnd_zero, edgeStart_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [refTriangle2D_points_one, refTriangle2D_points_two]
    norm_num
  · rw [edgeLength_def, edgeEnd_one, edgeStart_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [refTriangle2D_points_zero, refTriangle2D_points_two]
  · rw [edgeLength_def, edgeEnd_two, edgeStart_two, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [refTriangle2D_points_zero, refTriangle2D_points_one]

/-- Exact altitudes `(√2 / 2, 1, 1)` of `refTriangle2D`. -/
theorem triHeight_refTriangle2D :
    refTriangle2D.height 0 = Real.sqrt 2 / 2 ∧
      refTriangle2D.height 1 = 1 ∧
      refTriangle2D.height 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := edgeLength_refTriangle2D
  refine ⟨?_, ?_, ?_⟩
  · rw [triHeight_eq_two_mul_triArea_div_edgeLength, triArea_refTriangle2D, h0]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  · rw [triHeight_eq_two_mul_triArea_div_edgeLength, triArea_refTriangle2D, h1]; norm_num
  · rw [triHeight_eq_two_mul_triArea_div_edgeLength, triArea_refTriangle2D, h2]; norm_num

/-- Minimum altitude `√2 / 2` of `refTriangle2D`. -/
@[simp, grind =]
theorem minTriHeight_refTriangle2D : minTriHeight refTriangle2D = Real.sqrt 2 / 2 := by
  obtain ⟨h0, h1, h2⟩ := triHeight_refTriangle2D
  have hle : Real.sqrt 2 / 2 ≤ 1 := by
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine le_antisymm (h0 ▸ minTriHeight_le_height refTriangle2D 0) ?_
  rw [le_minTriHeight_iff]
  intro i
  fin_cases i
  · exact h0.ge
  · exact hle.trans h1.ge
  · exact hle.trans h2.ge

/-- Area `(1 / 2) / 4 ^ m` of any `m`-level midpoint subtriangle of `refTriangle2D`. -/
theorem triArea_iterMidpointChild_refTriangle2D (m : ℕ) (w : Fin m → Fin 4) :
    triArea (iterMidpointChild refTriangle2D m w) = (1 / 2 : ℝ) / 4 ^ m := by
  rw [triArea_iterMidpointChild, triArea_refTriangle2D]

/-- Minimum altitude `√2 / 2 ^ (m + 1)` of any `m`-level midpoint subtriangle of `refTriangle2D`.
-/
theorem minTriHeight_iterMidpointChild_refTriangle2D (m : ℕ) (w : Fin m → Fin 4) :
    minTriHeight (iterMidpointChild refTriangle2D m w) = Real.sqrt 2 / 2 ^ (m + 1) := by
  rw [minTriHeight_iterMidpointChild, minTriHeight_refTriangle2D, div_div, ← pow_succ']

end IteratedRefinement

end FiniteElement
