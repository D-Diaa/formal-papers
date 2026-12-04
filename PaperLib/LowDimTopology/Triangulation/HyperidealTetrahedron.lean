module

public import PaperLib.Geometry.Hyperbolic.HyperplanePolarity
public import Mathlib.Analysis.Convex.Combination

import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Beltrami–Klein Hyperideal Tetrahedra and Kojima Polar Truncation

This module develops the projective Beltrami–Klein and Lorentzian hyperboloid foundations of
three-dimensional hyperideal tetrahedra over `EuclideanSpace ℝ (Fin 3)`, including exterior segment
polarity, explicit polar edge truncation points, universe-polymorphic Lorentz-polar truncation
cells, Kojima's polar orthogonality and uniqueness theorems, convexity, compactness, open-ball
containment, nonempty topological interior, exact interior and frontier decomposition into hexagonal
side faces and triangular polar truncation faces, and permutation invariance. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.IdealTriangulation.polarTruncationPoint`: intersection point of an exterior segment
  with the polar truncation hyperplane of its first endpoint.
* `PaperLib.IdealTriangulation.polarTruncationCell`: universe-polymorphic Lorentz-polar
  truncation cell intersecting a subset `K ⊆ E` with polar half-spaces of an exterior family.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron`: Beltrami–Klein hyperideal tetrahedron in
  `EuclideanSpace ℝ (Fin 3)` with four ultra-ideal vertices and outward unit spacelike face normals.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.ofVertices`: canonical construction from four
  affinely independent exterior vertices whose six open edges meet `Metric.ball 0 1`.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.reindex`: vertex and face reindexing by
  `Equiv.Perm (Fin 4)`.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.truncatedKleinRegion`: compact truncated
  Beltrami–Klein polyhedral region cut out by the four face and four polar half-spaces.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.hyperidealTruncationFace`: triangular polar
  truncation face cut out by `kleinHyperplane (polarUnitNormal (T.vertex i))`.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.hyperidealSideFace`: hexagonal side face
  cut out by `kleinHyperplane (T.faceNormal f)`.

## Main results

* `PaperLib.IdealTriangulation.areUltraparallelPolar_polarUnitNormal_of_openSegment_meets_ball`:
  polar hyperplanes of exterior vertices joined by an edge meeting `Metric.ball 0 1` are
  ultraparallel.
* `PaperLib.IdealTriangulation.polarTruncationPoint_mem_ball`,
  `PaperLib.IdealTriangulation.polarTruncationPoint_mem_kleinHyperplane`: the polar truncation point
  lies on the polar hyperplane strictly inside `Metric.ball 0 1`.
* `PaperLib.IdealTriangulation.mem_polarTruncationCell`,
  `PaperLib.IdealTriangulation.convex_polarTruncationCell`,
  `PaperLib.IdealTriangulation.isCompact_polarTruncationCell`,
  `PaperLib.IdealTriangulation.polarTruncationCell_reindex`: inner-product characterization,
  convexity, compactness, monotonicity, and reindexing invariance of `polarTruncationCell`.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.faceNormal_eq_of_isSpacelikeUnit`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.ext`: uniqueness of outward face normals and
  extensionality on vertices.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.eq_polarUnitNormal_of_orthogonal_faces`
  (with polar orthogonality): Kojima's polar orthogonality and oriented uniqueness theorems.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.untruncatedKleinRegion_eq_convexHull`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.truncatedKleinRegion_eq_polarTruncationCell`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.convex_truncatedKleinRegion`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.isCompact_truncatedKleinRegion`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.truncatedKleinRegion_subset_ball`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.interior_truncatedKleinRegion_nonempty`:
  convexity, compactness, open-ball containment, and nonempty interior of the truncated region.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.hyperidealTruncationFace_pairwiseDisjoint`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.mem_interior_truncatedKleinRegion`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.frontier_truncatedKleinRegion_eq_union_faces`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.truncatedKleinRegion_reindex`:
  pairwise disjointness of the four truncation faces, exact open-inequality interior
  characterization, frontier decomposition into side and truncation faces, and permutation
  equivariance.

## References

* X. Bao and F. Bonahon, *Hyperideal polyhedra in hyperbolic 3-space*, Bull. Soc. Math. France
  130 (2002), 457–491, DOI: 10.24033/bsmf.2426.
* M. Fujii, *Hyperbolic 3-manifolds with totally geodesic boundary which are decomposed into
  hyperbolic truncated tetrahedra*, Tokyo J. Math. 13 (1990), 353–373,
  DOI: 10.3836/tjm/1270132267.
* S. Kojima, *Polyhedral decomposition of hyperbolic 3-manifolds with totally geodesic boundary*,
  Adv. Stud. Pure Math. 20 (1992), 93–112, DOI: 10.2969/aspm/02010093.
* M. Lackenby, *Word hyperbolic Dehn surgery*, Invent. Math. 140 (2000), 243–282,
  DOI: 10.1007/s002220000047.
* F. Luo and S. Tillmann, *Angle structures and normal surfaces*, Trans. Amer. Math. Soc. 360
  (2008), 2849–2866, DOI: 10.1090/s0002-9947-08-04301-8.
* A. Ushijima, *A volume formula for generalised hyperbolic tetrahedra*, Non-Euclidean Geometries,
  Kluwer Academic Publishers (2006), 249–265, DOI: 10.1007/0-387-29555-0_13.
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.Hyperboloid

namespace PaperLib.IdealTriangulation

open Set Matrix TauCeti TauCeti.Hyperboloid
open scoped InnerProductSpace

/-! ### 1. Beltrami–Klein exterior segments and polar truncation points -/

section ExteriorPolarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lf_smul_left (a : ℝ) (x y : ℝ × E) :
    lorentzForm (a • x) y = a * lorentzForm x y := by
  simp [map_smul]

private lemma lf_add_left (x₁ x₂ y : ℝ × E) :
    lorentzForm (x₁ + x₂) y = lorentzForm x₁ y + lorentzForm x₂ y := by
  simp [map_add]

private lemma lf_sub_left (x₁ x₂ y : ℝ × E) :
    lorentzForm (x₁ - x₂) y = lorentzForm x₁ y - lorentzForm x₂ y := by
  simp [map_sub]

private lemma norm_affine_comb_sq {v w : E} {a b : ℝ} :
    ‖a • v + b • w‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 + 2 * a * b * ⟪v, w⟫_ℝ + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Every Beltrami–Klein closed half-space `kleinHalfSpace u` is convex in `E`. -/
theorem convex_kleinHalfSpace (u : ℝ × E) : Convex ℝ (kleinHalfSpace u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_kleinHalfSpace] at hx hy ⊢
  have hcomb : ((1 : ℝ), a • x + b • y) = a • ((1 : ℝ), x) + b • ((1 : ℝ), y) :=
    Prod.ext (by simp [hab]) rfl
  rw [hcomb, lf_add_left, lf_smul_left, lf_smul_left]
  nlinarith

/-- Every Beltrami–Klein closed half-space `kleinHalfSpace u` is topologically closed in `E`. -/
theorem isClosed_kleinHalfSpace (u : ℝ × E) : IsClosed (kleinHalfSpace u) := by
  have heq : kleinHalfSpace u = {x : E | ⟪x, u.2⟫_ℝ - u.1 ≤ 0} := by
    ext x; simp [mem_kleinHalfSpace, lorentzForm_apply]
  rw [heq]
  exact isClosed_le ((continuous_id.inner continuous_const).sub continuous_const) continuous_const

/-- For `v ∈ kleinExterior E`, `kleinHalfSpace (polarUnitNormal v)` is `{x : E | ⟪x, v⟫_ℝ ≤ 1}`. -/
@[grind =]
theorem mem_kleinHalfSpace_polarUnitNormal_iff {v : E} (hv : v ∈ kleinExterior E) {x : E} :
    x ∈ kleinHalfSpace (polarUnitNormal v) ↔ ⟪x, v⟫_ℝ ≤ 1 := by
  have h1 : 1 < ‖v‖ := mem_kleinExterior.mp hv
  have hpos : 0 < (Real.sqrt (‖v‖ ^ 2 - 1))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  rw [mem_kleinHalfSpace, polarUnitNormal_def, map_smul, smul_eq_mul, lorentzForm_apply, one_mul,
    mul_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
    fun h ↦ Or.inl ⟨hpos.le, by linarith⟩⟩

/-- For `v ∈ kleinExterior E`, `kleinHyperplane (polarUnitNormal v)` is `{x : E | ⟪x, v⟫_ℝ = 1}`. -/
@[grind =]
theorem mem_kleinHyperplane_polarUnitNormal_iff {v : E} (hv : v ∈ kleinExterior E) {x : E} :
    x ∈ kleinHyperplane (polarUnitNormal v) ↔ ⟪x, v⟫_ℝ = 1 := by
  have h1 : 1 < ‖v‖ := mem_kleinExterior.mp hv
  have hs : 0 < Real.sqrt (‖v‖ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [mem_kleinHyperplane, polarUnitNormal_def, map_smul, smul_eq_mul, lorentzForm_apply, one_mul,
    mul_eq_zero]
  exact ⟨fun h ↦ by linarith [h.resolve_left (inv_ne_zero hs.ne')], fun h ↦ Or.inr (by linarith)⟩

/-- **Coordinate-free Kojima orthogonality**: if `v` lies on `kleinHyperplane n`, then
`polarUnitNormal v` is Lorentz-orthogonal to `n`. -/
theorem lorentzForm_polarUnitNormal_eq_zero_of_mem_kleinHyperplane (v : E) {n : ℝ × E}
    (hv : v ∈ kleinHyperplane n) :
    lorentzForm (polarUnitNormal v) n = 0 := by
  rw [polarUnitNormal_def, lf_smul_left, mem_kleinHyperplane.mp hv, mul_zero]

/-- If `v, w ∈ kleinExterior E` have an open segment meeting `Metric.ball 0 1`, then
`⟪v, w⟫_ℝ < 1`. -/
theorem inner_lt_one_of_openSegment_meets_ball {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    ⟪v, w⟫_ℝ < 1 := by
  obtain ⟨y, ⟨a, b, ha, hb, hab, rfl⟩, hy_ball⟩ := hseg
  have hv1 : 1 < ‖v‖ ^ 2 := by nlinarith [mem_kleinExterior.mp hv]
  have hw1 : 1 < ‖w‖ ^ 2 := by nlinarith [mem_kleinExterior.mp hw]
  have hy1 : ‖a • v + b • w‖ ^ 2 < 1 := by
    have hlt : ‖a • v + b • w‖ < 1 := mem_ball_zero_iff.mp hy_ball
    nlinarith [norm_nonneg (a • v + b • w)]
  rw [norm_affine_comb_sq] at hy1
  by_contra hge
  have hab_sq : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  nlinarith [mul_pos ha hb, sq_pos_of_pos ha, sq_pos_of_pos hb]

/-- If `v, w ∈ kleinExterior E` are joined by an open segment meeting `Metric.ball 0 1`, their
polar unit normals satisfy `lorentzForm (polarUnitNormal v) (polarUnitNormal w) < -1`. -/
theorem lorentzForm_polarUnitNormal_lt_neg_one_of_openSegment_meets_ball {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    lorentzForm (polarUnitNormal v) (polarUnitNormal w) < -1 := by
  have hvw : ⟪v, w⟫_ℝ < 1 := inner_lt_one_of_openSegment_meets_ball hv hw hseg
  rcases hseg with ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hy_ball⟩
  have hv_pos : 0 < ‖v‖ ^ 2 - 1 := by nlinarith [mem_kleinExterior.mp hv]
  have hw_pos : 0 < ‖w‖ ^ 2 - 1 := by nlinarith [mem_kleinExterior.mp hw]
  have hy1 : ‖a • v + b • w‖ ^ 2 - 1 < 0 := by
    have hlt : ‖a • v + b • w‖ < 1 := mem_ball_zero_iff.mp hy_ball
    nlinarith [norm_nonneg (a • v + b • w)]
  have hexp : ‖a • v + b • w‖ ^ 2 - 1 =
      a ^ 2 * (‖v‖ ^ 2 - 1) + 2 * a * b * (⟪v, w⟫_ℝ - 1) + b ^ 2 * (‖w‖ ^ 2 - 1) := by
    have h1 : (1 : ℝ) = (a + b) ^ 2 := by rw [hab]; norm_num
    rw [norm_affine_comb_sq]
    conv_lhs => rw [h1]
    ring
  have hdisc : (‖v‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) < (1 - ⟪v, w⟫_ℝ) ^ 2 := by
    have hcomb : (a * (‖v‖ ^ 2 - 1) + b * (⟪v, w⟫_ℝ - 1)) ^ 2 +
        b ^ 2 * ((‖v‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) - (1 - ⟪v, w⟫_ℝ) ^ 2) =
        (‖v‖ ^ 2 - 1) * (‖a • v + b • w‖ ^ 2 - 1) := by rw [hexp]; ring
    nlinarith [mul_neg_of_pos_of_neg hv_pos hy1,
      sq_nonneg (a * (‖v‖ ^ 2 - 1) + b * (⟪v, w⟫_ℝ - 1)), sq_pos_of_pos hb]
  have hs_v : 0 < Real.sqrt (‖v‖ ^ 2 - 1) := Real.sqrt_pos.mpr hv_pos
  have hs_w : 0 < Real.sqrt (‖w‖ ^ 2 - 1) := Real.sqrt_pos.mpr hw_pos
  have hsqrt_lt : Real.sqrt (‖v‖ ^ 2 - 1) * Real.sqrt (‖w‖ ^ 2 - 1) < 1 - ⟪v, w⟫_ℝ := by
    rw [← Real.sqrt_mul hv_pos.le]; exact (Real.sqrt_lt' (by linarith)).mpr hdisc
  rw [polarUnitNormal_def, polarUnitNormal_def, lf_smul_left, map_smul, smul_eq_mul,
    lorentzForm_apply, one_mul]
  have hdiv : (⟪v, w⟫_ℝ - 1) / (Real.sqrt (‖v‖ ^ 2 - 1) * Real.sqrt (‖w‖ ^ 2 - 1)) < -1 := by
    rw [div_lt_iff₀ (mul_pos hs_v hs_w)]; linarith
  linarith [show (Real.sqrt (‖v‖ ^ 2 - 1))⁻¹ * ((Real.sqrt (‖w‖ ^ 2 - 1))⁻¹ * (⟪v, w⟫_ℝ - 1)) =
      (⟪v, w⟫_ℝ - 1) / (Real.sqrt (‖v‖ ^ 2 - 1) * Real.sqrt (‖w‖ ^ 2 - 1)) by ring]

/-- Polar truncation hyperplanes of two exterior vertices joined by an edge meeting
`Metric.ball 0 1` are ultraparallel. -/
theorem areUltraparallelPolar_polarUnitNormal_of_openSegment_meets_ball {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    AreUltraparallelPolar (polarUnitNormal v) (polarUnitNormal w) := by
  have hlt := lorentzForm_polarUnitNormal_lt_neg_one_of_openSegment_meets_ball hv hw hseg
  exact ⟨isSpacelikeUnit_polarUnitNormal hv, isSpacelikeUnit_polarUnitNormal hw,
    by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Explicit intersection point where the segment from `v ∈ kleinExterior E` to `w` crosses the
polar truncation hyperplane `kleinHyperplane (polarUnitNormal v)`. -/
noncomputable def polarTruncationPoint (v w : E) : E :=
  ((1 - ⟪w, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ)) • v +
    ((‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ)) • w

lemma polarTruncationPoint_def (v w : E) :
    polarTruncationPoint v w =
      ((1 - ⟪w, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ)) • v +
        ((‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ)) • w := by rfl

/-- `polarTruncationPoint v w` lies on `openSegment ℝ v w`. -/
theorem polarTruncationPoint_mem_openSegment {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    polarTruncationPoint v w ∈ openSegment ℝ v w := by
  have hvw : ⟪w, v⟫_ℝ < 1 := by
    rw [real_inner_comm]; exact inner_lt_one_of_openSegment_meets_ball hv hw hseg
  have hv1 : 1 < ‖v‖ ^ 2 := by nlinarith [mem_kleinExterior.mp hv]
  have hden : 0 < ‖v‖ ^ 2 - ⟪w, v⟫_ℝ := by linarith
  rw [polarTruncationPoint_def]
  exact ⟨(1 - ⟪w, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ), (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ),
    div_pos (by linarith) hden, div_pos (by linarith) hden,
    by field_simp [hden.ne']; ring, rfl⟩

/-- `⟪polarTruncationPoint v w, v⟫_ℝ = 1`. -/
@[simp, grind =]
theorem inner_polarTruncationPoint_self {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    ⟪polarTruncationPoint v w, v⟫_ℝ = 1 := by
  have hvw : ⟪w, v⟫_ℝ < 1 := by
    rw [real_inner_comm]; exact inner_lt_one_of_openSegment_meets_ball hv hw hseg
  have hv1 : 1 < ‖v‖ ^ 2 := by nlinarith [mem_kleinExterior.mp hv]
  have hden : ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ≠ 0 := by linarith
  rw [polarTruncationPoint_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp [hden]; ring

/-- `polarTruncationPoint v w` lies on `kleinHyperplane (polarUnitNormal v)`. -/
theorem polarTruncationPoint_mem_kleinHyperplane {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    polarTruncationPoint v w ∈ kleinHyperplane (polarUnitNormal v) :=
  (mem_kleinHyperplane_polarUnitNormal_iff hv).mpr (inner_polarTruncationPoint_self hv hw hseg)

/-- `polarTruncationPoint v w` lies strictly inside the open Klein unit ball `Metric.ball 0 1`. -/
theorem polarTruncationPoint_mem_ball {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    polarTruncationPoint v w ∈ Metric.ball (0 : E) 1 := by
  have hvw : ⟪w, v⟫_ℝ < 1 := by
    rw [real_inner_comm]; exact inner_lt_one_of_openSegment_meets_ball hv hw hseg
  rcases hseg with ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hy_ball⟩
  set y₀ : E := a • v + b • w
  have hv_pos : 0 < ‖v‖ ^ 2 - 1 := by nlinarith [mem_kleinExterior.mp hv]
  have hy_pos : 0 < 1 - ‖y₀‖ ^ 2 := by
    have hlt : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy_ball
    nlinarith [norm_nonneg y₀]
  have hden_vw : 0 < ‖v‖ ^ 2 - ⟪w, v⟫_ℝ := by linarith
  have ha_eq : a = 1 - b := by linarith
  have hy_in : ⟪y₀, v⟫_ℝ = a * ‖v‖ ^ 2 + b * ⟪w, v⟫_ℝ := by
    dsimp only [y₀]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hden_vy : ‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ = b * (‖v‖ ^ 2 - ⟪w, v⟫_ℝ) := by
    rw [hy_in, ha_eq]; ring
  have hvy_pos : 0 < ‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ := by rw [hden_vy]; exact mul_pos hb hden_vw
  have hq_eq : polarTruncationPoint v w =
      ((1 - ⟪y₀, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ)) • v +
        ((‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ)) • y₀ := by
    have hc1 : (1 - ⟪y₀, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ) +
        (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ) * a =
        (1 - ⟪w, v⟫_ℝ) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ) := by
      rw [hden_vy, hy_in, ha_eq]; field_simp [hb.ne', hden_vw.ne']; ring
    have hc2 : (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ) * b =
        (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 - ⟪w, v⟫_ℝ) := by
      rw [hden_vy]; field_simp [hb.ne', hden_vw.ne']
    dsimp only [y₀]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hc1, hc2, polarTruncationPoint_def]
  have hvy_ne : ‖v‖ ^ 2 - ⟪v, y₀⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact hvy_pos.ne'
  have hnorm_q : (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ) ^ 2 * (1 - ‖polarTruncationPoint v w‖ ^ 2) =
      (‖v‖ ^ 2 - 1) * ((⟪y₀, v⟫_ℝ - 1) ^ 2 + (‖v‖ ^ 2 - 1) * (1 - ‖y₀‖ ^ 2)) := by
    rw [hq_eq, norm_affine_comb_sq, real_inner_comm v y₀]
    field_simp [hvy_ne]
    ring
  have hpos_rhs : 0 < (‖v‖ ^ 2 - 1) * ((⟪y₀, v⟫_ℝ - 1) ^ 2 + (‖v‖ ^ 2 - 1) * (1 - ‖y₀‖ ^ 2)) :=
    mul_pos hv_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hv_pos hy_pos))
  have h1_q : 0 < 1 - ‖polarTruncationPoint v w‖ ^ 2 :=
    pos_of_mul_pos_right (by linarith) (sq_nonneg (‖v‖ ^ 2 - ⟪y₀, v⟫_ℝ))
  rw [mem_ball_zero_iff]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (by linarith)

/-- `polarTruncationPoint v w` lies strictly on the ball side of `polarUnitNormal w`. -/
theorem inner_polarTruncationPoint_right_lt_one {v w : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty) :
    ⟪polarTruncationPoint v w, w⟫_ℝ < 1 := by
  set q := polarTruncationPoint v w
  have hq_norm : ‖q‖ ^ 2 < 1 := by
    have hlt := mem_ball_zero_iff.mp (polarTruncationPoint_mem_ball hv hw hseg)
    nlinarith [norm_nonneg q]
  obtain ⟨a, b, _ha, hb, hab, hq_eq⟩ := polarTruncationPoint_mem_openSegment hv hw hseg
  have hqv : ⟪q, v⟫_ℝ = 1 := inner_polarTruncationPoint_self hv hw hseg
  have hsq : ‖q‖ ^ 2 = a * 1 + b * ⟪q, w⟫_ℝ := by
    calc ‖q‖ ^ 2 = ⟪a • v + b • w, q⟫_ℝ := by rw [hq_eq, real_inner_self_eq_norm_sq]
      _ = a * ⟪q, v⟫_ℝ + b * ⟪q, w⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm v q, real_inner_comm w q]
      _ = a * 1 + b * ⟪q, w⟫_ℝ := by rw [hqv]
  nlinarith

/-- If `⟪v, z⟫_ℝ < 1` and `⟪w, z⟫_ℝ < 1`, then `⟪polarTruncationPoint v w, z⟫_ℝ < 1`. -/
theorem inner_polarTruncationPoint_lt_one_of_lt {v w z : E}
    (hv : v ∈ kleinExterior E) (hw : w ∈ kleinExterior E)
    (hseg : (openSegment ℝ v w ∩ Metric.ball (0 : E) 1).Nonempty)
    (hvz : ⟪v, z⟫_ℝ < 1) (hwz : ⟪w, z⟫_ℝ < 1) :
    ⟪polarTruncationPoint v w, z⟫_ℝ < 1 := by
  obtain ⟨a, b, ha, hb, hab, hq⟩ := polarTruncationPoint_mem_openSegment hv hw hseg
  rw [← hq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

end ExteriorPolarity

/-! ### 2. Universe-polymorphic Lorentz-polar truncation cells -/

section PolarTruncationCells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι ι' : Type*}

/-- The **Lorentz-polar truncation cell** of a subset `K ⊆ E` by a family of exterior directions
`v : ι → E`, defined by intersecting `K` with the Beltrami–Klein polar half-spaces determined by
`polarUnitNormal (v i)`. -/
noncomputable def polarTruncationCell (K : Set E) (v : ι → E) : Set E :=
  K ∩ ⋂ i : ι, kleinHalfSpace (polarUnitNormal (v i))

/-- Definitional expansion of `polarTruncationCell`. -/
theorem polarTruncationCell_def (K : Set E) (v : ι → E) :
    polarTruncationCell K v = K ∩ ⋂ i : ι, kleinHalfSpace (polarUnitNormal (v i)) := by rfl

/-- Membership in `polarTruncationCell K v` for an exterior family `v` is characterized by
membership in `K` together with the inner-product inequalities `⟪x, v i⟫_ℝ ≤ 1`. -/
@[grind =]
theorem mem_polarTruncationCell {K : Set E} {v : ι → E} (hv : ∀ i, v i ∈ kleinExterior E)
    {x : E} :
    x ∈ polarTruncationCell K v ↔ x ∈ K ∧ ∀ i, ⟪x, v i⟫_ℝ ≤ 1 := by
  simp only [polarTruncationCell_def, mem_inter_iff, mem_iInter, hv,
    mem_kleinHalfSpace_polarUnitNormal_iff]

/-- Truncating a convex set by Lorentz-polar half-spaces preserves convexity. -/
theorem convex_polarTruncationCell {K : Set E} (hK : Convex ℝ K) (v : ι → E) :
    Convex ℝ (polarTruncationCell K v) :=
  hK.inter (convex_iInter fun i ↦ convex_kleinHalfSpace (polarUnitNormal (v i)))

/-- Truncating a closed set by Lorentz-polar half-spaces preserves closedness. -/
theorem isClosed_polarTruncationCell {K : Set E} (hK : IsClosed K) (v : ι → E) :
    IsClosed (polarTruncationCell K v) :=
  hK.inter (isClosed_iInter fun i ↦ isClosed_kleinHalfSpace (polarUnitNormal (v i)))

/-- Truncating a compact set by Lorentz-polar half-spaces preserves compactness. -/
theorem isCompact_polarTruncationCell {K : Set E} (hK : IsCompact K) (v : ι → E) :
    IsCompact (polarTruncationCell K v) :=
  hK.inter_right (isClosed_iInter fun i ↦ isClosed_kleinHalfSpace (polarUnitNormal (v i)))

/-- `polarTruncationCell` is monotone in the base set `K`. -/
theorem polarTruncationCell_mono_set {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) (v : ι → E) :
    polarTruncationCell K₁ v ⊆ polarTruncationCell K₂ v :=
  inter_subset_inter_left _ hK

/-- Pulling back the indexing family of truncating vectors enlarges `polarTruncationCell`. -/
theorem polarTruncationCell_anti_index (K : Set E) (v : ι → E) (g : ι' → ι) :
    polarTruncationCell K v ⊆ polarTruncationCell K (v ∘ g) := by
  intro x hx
  refine ⟨hx.1, mem_iInter.mpr fun j ↦ ?_⟩
  exact mem_iInter.mp hx.2 (g j)

/-- Reindexing the truncating vectors along an equivalence leaves `polarTruncationCell`
invariant. -/
theorem polarTruncationCell_reindex (K : Set E) (v : ι → E) (e : ι' ≃ ι) :
    polarTruncationCell K (v ∘ e) = polarTruncationCell K v := by
  refine Subset.antisymm ?_ (polarTruncationCell_anti_index K v e)
  intro x hx
  refine ⟨hx.1, mem_iInter.mpr fun i ↦ ?_⟩
  simpa using mem_iInter.mp hx.2 (e.symm i)

/-- Truncating by an empty family leaves the base set `K` unchanged. -/
theorem polarTruncationCell_empty [IsEmpty ι] (K : Set E) (v : ι → E) :
    polarTruncationCell K v = K := by
  simp [polarTruncationCell_def]

/-- If `0 ∈ K` and all truncating vectors lie in `kleinExterior E`, then `0` belongs to
`polarTruncationCell K v`. -/
theorem zero_mem_polarTruncationCell {K : Set E} (h0 : (0 : E) ∈ K) {v : ι → E}
    (hv : ∀ i, v i ∈ kleinExterior E) :
    (0 : E) ∈ polarTruncationCell K v := by
  rw [mem_polarTruncationCell hv]
  exact ⟨h0, fun i ↦ by rw [inner_zero_left]; norm_num⟩

end PolarTruncationCells

/-! ### 3. Beltrami–Klein hyperideal tetrahedra -/

/-- A **Beltrami–Klein hyperideal tetrahedron** in `EuclideanSpace ℝ (Fin 3)`, consisting of four
affinely independent ultra-ideal vertices strictly outside the closed unit ball whose six open
edges all intersect `Metric.ball 0 1`, together with the four outward unit spacelike Lorentzian
face normals. -/
structure HyperidealTetrahedron where
  /-- The four ultra-ideal vertices in ambient Beltrami–Klein 3-space. -/
  vertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  /-- The outward unit spacelike Lorentzian normals of the four opposite faces. -/
  faceNormal : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)
  /-- Every vertex lies strictly outside the closed Klein unit ball (`1 < ‖vertex i‖`). -/
  vertex_mem_exterior : ∀ i : Fin 4, vertex i ∈ kleinExterior (EuclideanSpace ℝ (Fin 3))
  /-- The four vertices are affinely independent in `ℝ³`. -/
  affineIndependent : AffineIndependent ℝ vertex
  /-- Every open Euclidean edge between distinct vertices meets `Metric.ball 0 1`. -/
  edge_meets_ball :
    ∀ i j : Fin 4, i ≠ j → (openSegment ℝ (vertex i) (vertex j) ∩ Metric.ball 0 1).Nonempty
  /-- Every face normal is a unit spacelike vector. -/
  isSpacelikeUnit_faceNormal : ∀ f : Fin 4, IsSpacelikeUnit (faceNormal f)
  /-- Every vertex `i ≠ f` lies on the Beltrami–Klein hyperplane of `faceNormal f`. -/
  vertex_mem_faceHyperplane : ∀ i f : Fin 4, i ≠ f → vertex i ∈ kleinHyperplane (faceNormal f)
  /-- Vertex `f` lies strictly on the inward side of the opposite face hyperplane. -/
  vertex_interior_side : ∀ f : Fin 4, lorentzForm ((1 : ℝ), vertex f) (faceNormal f) < 0

section TetrahedronHelpers

private lemma linearIndependent_lift_of_affineIndependent {ι E : Type*} [AddCommGroup E]
    [Module ℝ E] {p : ι → E} (hp : AffineIndependent ℝ p) :
    LinearIndependent ℝ (fun i ↦ ((1 : ℝ), p i)) := by
  rw [linearIndependent_iff']
  intro s w hsum
  have h1 : ∑ i ∈ s, w i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hsum
  have h2 : ∑ i ∈ s, w i • p i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  exact hp.eq_zero_of_sum_eq_zero h1 h2

private lemma mem_convexHull_range_fintype_iff {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] {v : ι → E} {x : E} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w₀, hw₀, hsum, hcomb⟩
    rw [Finset.affineCombination_eq_linear_combination s v w₀ hsum] at hcomb
    refine ⟨fun i ↦ if i ∈ s then w₀ i else 0, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only; by_cases hi : i ∈ s <;> simp [hi, hw₀]
    · simpa [Finset.sum_ite_mem, Finset.univ_inter] using hsum
    · simpa [ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hcomb
  · rintro ⟨w, hw₀, hsum, rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw₀ hsum (fun i ↦ Set.mem_range_self i) rfl

private lemma lorentzForm_pos_of_orthogonal_timelike_three
    {t ξ : ℝ × EuclideanSpace ℝ (Fin 3)}
    (ht : lorentzForm t t < 0) (horth : lorentzForm t ξ = 0) (hξ : ξ ≠ 0) :
    0 < lorentzForm ξ ξ := by
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at ht ⊢
  rw [lorentzForm_comm, lorentzForm_apply] at horth
  have ht_norm : ‖t.2‖ ^ 2 < t.1 ^ 2 := by linarith
  have ht1 : 0 < t.1 ^ 2 := lt_of_le_of_lt (sq_nonneg ‖t.2‖) ht_norm
  have hcs : ⟪ξ.2, t.2⟫_ℝ ^ 2 ≤ ‖ξ.2‖ ^ 2 * ‖t.2‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le ξ.2 t.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    linarith [sq ⟪ξ.2, t.2⟫_ℝ]
  have hξ2 : 0 < ‖ξ.2‖ ^ 2 := by
    by_contra hle
    have h0 : ξ.2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (not_lt.mp hle) (sq_nonneg _)))
    have h1 : ξ.1 * t.1 = 0 := by rw [h0, inner_zero_left] at horth; linarith
    have ht1_ne : t.1 ≠ 0 := fun h ↦ by rw [h] at ht1; norm_num at ht1
    exact hξ (Prod.ext ((mul_eq_zero.mp h1).resolve_right ht1_ne) h0)
  have hprod : ξ.1 ^ 2 * t.1 ^ 2 < ‖ξ.2‖ ^ 2 * t.1 ^ 2 := by
    calc ξ.1 ^ 2 * t.1 ^ 2 = (ξ.1 * t.1) ^ 2 := by ring
      _ = ⟪ξ.2, t.2⟫_ℝ ^ 2 := by rw [show ξ.1 * t.1 = ⟪ξ.2, t.2⟫_ℝ by linarith]
      _ ≤ ‖ξ.2‖ ^ 2 * ‖t.2‖ ^ 2 := hcs
      _ < ‖ξ.2‖ ^ 2 * t.1 ^ 2 := mul_lt_mul_of_pos_left ht_norm hξ2
  nlinarith

private lemma eq_zero_of_lorentzForm_eq_zero_four {m : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hm : LinearIndependent ℝ m) {z : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hz : ∀ j : Fin 4, lorentzForm z (m j) = 0) : z = 0 := by
  have heq : z + dualFaceVec m 0 = dualFaceVec m 0 :=
    dualFaceVec_eq_of_lorentzForm hm fun j ↦ by
      rw [lf_add_left, hz j, zero_add, lorentzForm_dualFaceVec_normal hm 0 j]
  simpa using heq

end TetrahedronHelpers

namespace HyperidealTetrahedron

/-- The four lifted vertex vectors `(1, T.vertex i)` are linearly independent. -/
theorem linearIndependent_liftVertex (T : HyperidealTetrahedron) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ ((1 : ℝ), T.vertex i)) :=
  linearIndependent_lift_of_affineIndependent T.affineIndependent

/-- Distinct indices of `T` give distinct vertices. -/
theorem vertex_injective (T : HyperidealTetrahedron) : Function.Injective T.vertex :=
  T.affineIndependent.injective

/-- The four face normals of `T` are linearly independent in `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
theorem linearIndependent_faceNormal (T : HyperidealTetrahedron) :
    LinearIndependent ℝ T.faceNormal := by
  rw [Fintype.linearIndependent_iff]
  intro c hc f
  have hpair : lorentzForm ((1 : ℝ), T.vertex f) (∑ j : Fin 4, c j • T.faceNormal j) = 0 := by
    rw [hc, map_zero]
  rw [map_sum] at hpair
  have hsum : ∑ j : Fin 4, lorentzForm ((1 : ℝ), T.vertex f) (c j • T.faceNormal j) =
      c f * lorentzForm ((1 : ℝ), T.vertex f) (T.faceNormal f) := by
    rw [Finset.sum_eq_single f]
    · rw [map_smul, smul_eq_mul]
    · intro j _ hjf
      rw [map_smul, smul_eq_mul, mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane f j hjf.symm),
        mul_zero]
    · intro hf; exact (hf (Finset.mem_univ f)).elim
  rw [hsum] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right (T.vertex_interior_side f).ne

/-- **Uniqueness of outward unit spacelike face normals** on `HyperidealTetrahedron`. -/
theorem faceNormal_eq_of_isSpacelikeUnit (T : HyperidealTetrahedron) {f : Fin 4}
    {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : IsSpacelikeUnit w)
    (horth : ∀ i : Fin 4, i ≠ f → T.vertex i ∈ kleinHyperplane w)
    (hneg : lorentzForm ((1 : ℝ), T.vertex f) w < 0) :
    w = T.faceNormal f := by
  set α : ℝ := lorentzForm ((1 : ℝ), T.vertex f) w
  set β : ℝ := lorentzForm ((1 : ℝ), T.vertex f) (T.faceNormal f)
  have hα : α < 0 := hneg
  have hβ : β < 0 := T.vertex_interior_side f
  have hzero : β • w - α • T.faceNormal f = 0 :=
    eq_zero_of_lorentzForm_eq_zero_four T.linearIndependent_liftVertex fun i ↦ by
      rw [lorentzForm_comm, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      by_cases hif : i = f
      · subst hif; dsimp only [α, β]; ring
      · rw [mem_kleinHyperplane.mp (horth i hif),
          mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif)]; ring
  have hw_eq : w = (α / β) • T.faceNormal f := by
    have h1 : β • w = α • T.faceNormal f := sub_eq_zero.mp hzero
    calc w = β⁻¹ • (β • w) := by rw [smul_smul, inv_mul_cancel₀ hβ.ne, one_smul]
      _ = (α / β) • T.faceNormal f := by rw [h1, smul_smul, div_eq_inv_mul]
  have hr_pos : 0 < α / β := div_pos_of_neg_of_neg hα hβ
  have hsq : (α / β) ^ 2 = 1 := by
    have hu := isSpacelikeUnit_iff.mp hw
    rw [hw_eq, lf_smul_left, map_smul, smul_eq_mul,
      isSpacelikeUnit_iff.mp (T.isSpacelikeUnit_faceNormal f), mul_one] at hu
    nlinarith
  rw [hw_eq, show α / β = 1 by nlinarith, one_smul]

/-- Two `HyperidealTetrahedron`s with the same vertices are equal. -/
@[ext]
theorem ext {T₁ T₂ : HyperidealTetrahedron} (h : ∀ i : Fin 4, T₁.vertex i = T₂.vertex i) :
    T₁ = T₂ := by
  have hv : T₁.vertex = T₂.vertex := funext h
  cases T₁ with | mk v₁ n₁ he₁ ha₁ hb₁ hu₁ hm₁ hi₁ =>
  cases T₂ with | mk v₂ n₂ he₂ ha₂ hb₂ hu₂ hm₂ hi₂ =>
  dsimp only at hv; subst hv
  have hn : n₁ = n₂ := funext fun f ↦
    faceNormal_eq_of_isSpacelikeUnit ⟨v₁, n₂, he₂, ha₂, hb₂, hu₂, hm₂, hi₂⟩
      (hu₁ f) (fun i hif ↦ hm₁ i f hif) (hi₁ f)
  subst hn; rfl

/-- Construct a `HyperidealTetrahedron` canonically from any four affinely independent exterior
vertices whose six open edges intersect `Metric.ball 0 1`. -/
noncomputable def ofVertices (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hv_ext : ∀ i : Fin 4, v i ∈ kleinExterior (EuclideanSpace ℝ (Fin 3)))
    (haff : AffineIndependent ℝ v)
    (hedge : ∀ i j : Fin 4, i ≠ j → (openSegment ℝ (v i) (v j) ∩ Metric.ball 0 1).Nonempty) :
    HyperidealTetrahedron := by
  let V : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := fun i ↦ ((1 : ℝ), v i)
  have hli : LinearIndependent ℝ V := linearIndependent_lift_of_affineIndependent haff
  let u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := fun f ↦ dualFaceVec V f
  have hu_pair : ∀ i f : Fin 4, lorentzForm (V i) (u f) = if f = i then -1 else 0 := fun i f ↦ by
    rw [lorentzForm_comm]; exact lorentzForm_dualFaceVec_normal hli f i
  have hu_pos : ∀ f : Fin 4, 0 < lorentzForm (u f) (u f) := fun f ↦ by
    let i : Fin 4 := if f = 0 then 1 else 0
    let j : Fin 4 := if f = 0 ∨ f = 1 then 2 else 1
    have hif : i ≠ f := by fin_cases f <;> decide
    have hjf : j ≠ f := by fin_cases f <;> decide
    have hij : i ≠ j := by fin_cases f <;> decide
    obtain ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, hp_ball⟩ := hedge i j hij
    have hp_v : ((1 : ℝ), a • v i + b • v j) = a • V i + b • V j :=
      Prod.ext (by simp [V, hab]) rfl
    have horth : lorentzForm ((1 : ℝ), a • v i + b • v j) (u f) = 0 := by
      rw [hp_v, lf_add_left, lf_smul_left, lf_smul_left, hu_pair i f, hu_pair j f]
      simp [hif.symm, hjf.symm]
    have htime : lorentzForm ((1 : ℝ), a • v i + b • v j) ((1 : ℝ), a • v i + b • v j) < 0 := by
      rw [lorentzForm_apply, real_inner_self_eq_norm_sq, one_mul]
      have hlt : ‖a • v i + b • v j‖ < 1 := mem_ball_zero_iff.mp hp_ball
      nlinarith [norm_nonneg (a • v i + b • v j)]
    have hne : u f ≠ 0 := fun h0 ↦ by
      have := hu_pair f f; rw [h0, map_zero] at this; norm_num at this
    exact lorentzForm_pos_of_orthogonal_timelike_three htime horth hne
  exact
    { vertex := v
      faceNormal := fun f ↦ (Real.sqrt (lorentzForm (u f) (u f)))⁻¹ • u f
      vertex_mem_exterior := hv_ext
      affineIndependent := haff
      edge_meets_ball := hedge
      isSpacelikeUnit_faceNormal := fun f ↦ by
        have hsq : Real.sqrt (lorentzForm (u f) (u f)) *
            Real.sqrt (lorentzForm (u f) (u f)) = lorentzForm (u f) (u f) :=
          Real.mul_self_sqrt (hu_pos f).le
        have hs : Real.sqrt (lorentzForm (u f) (u f)) ≠ 0 :=
          (Real.sqrt_pos.mpr (hu_pos f)).ne'
        rw [isSpacelikeUnit_iff, lf_smul_left, map_smul, smul_eq_mul]
        calc (Real.sqrt (lorentzForm (u f) (u f)))⁻¹ *
              ((Real.sqrt (lorentzForm (u f) (u f)))⁻¹ * lorentzForm (u f) (u f))
            = ((Real.sqrt (lorentzForm (u f) (u f)))⁻¹ *
                (Real.sqrt (lorentzForm (u f) (u f)))⁻¹) *
              (Real.sqrt (lorentzForm (u f) (u f)) *
                Real.sqrt (lorentzForm (u f) (u f))) := by rw [hsq]; ring
          _ = 1 := by field_simp [hs]
      vertex_mem_faceHyperplane := fun i f hif ↦ by
        rw [mem_kleinHyperplane, map_smul, smul_eq_mul, hu_pair i f]
        simp [hif.symm]
      vertex_interior_side := fun f ↦ by
        rw [map_smul, smul_eq_mul, hu_pair f f]
        simp only [↓reduceIte, mul_neg, mul_one, neg_lt_zero, inv_pos]
        exact Real.sqrt_pos.mpr (hu_pos f) }

theorem ofVertices_def (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hv_ext : ∀ i : Fin 4, v i ∈ kleinExterior (EuclideanSpace ℝ (Fin 3)))
    (haff : AffineIndependent ℝ v)
    (hedge : ∀ i j : Fin 4, i ≠ j → (openSegment ℝ (v i) (v j) ∩ Metric.ball 0 1).Nonempty) :
    (ofVertices v hv_ext haff hedge).vertex = v ∧
      (ofVertices v hv_ext haff hedge).faceNormal =
        fun f ↦
          let u := dualFaceVec (fun i : Fin 4 ↦ ((1 : ℝ), v i)) f
          (Real.sqrt (lorentzForm u u))⁻¹ • u := by
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem vertex_ofVertices (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hv_ext : ∀ i : Fin 4, v i ∈ kleinExterior (EuclideanSpace ℝ (Fin 3)))
    (haff : AffineIndependent ℝ v)
    (hedge : ∀ i j : Fin 4, i ≠ j → (openSegment ℝ (v i) (v j) ∩ Metric.ball 0 1).Nonempty)
    (i : Fin 4) :
    (ofVertices v hv_ext haff hedge).vertex i = v i := by rfl

/-- Reindex the vertices and faces of a `HyperidealTetrahedron` by a permutation of `Fin 4`. -/
def reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4)) : HyperidealTetrahedron where
  vertex := T.vertex ∘ σ
  faceNormal := T.faceNormal ∘ σ
  vertex_mem_exterior i := T.vertex_mem_exterior (σ i)
  affineIndependent := T.affineIndependent.comp_embedding σ.toEmbedding
  edge_meets_ball i j hij := T.edge_meets_ball (σ i) (σ j) (σ.injective.ne hij)
  isSpacelikeUnit_faceNormal f := T.isSpacelikeUnit_faceNormal (σ f)
  vertex_mem_faceHyperplane i f hif := T.vertex_mem_faceHyperplane (σ i) (σ f) (σ.injective.ne hif)
  vertex_interior_side f := T.vertex_interior_side (σ f)

theorem reindex_def (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4)) :
    (T.reindex σ).vertex = T.vertex ∘ σ ∧
      (T.reindex σ).faceNormal = T.faceNormal ∘ σ := by
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem vertex_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (T.reindex σ).vertex i = T.vertex (σ i) := by rfl

@[simp, grind =]
theorem faceNormal_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4)) (f : Fin 4) :
    (T.reindex σ).faceNormal f = T.faceNormal (σ f) := by rfl

/-! #### Kojima's polar truncation orthogonality and uniqueness -/

/-- **Kojima's Lemma**: `polarUnitNormal (T.vertex i)` is Lorentz-orthogonal to all three faces
adjacent to vertex `i`. -/
theorem lorentzForm_polarUnitNormal_faceNormal_eq_zero (T : HyperidealTetrahedron)
    {i f : Fin 4} (hif : i ≠ f) :
    lorentzForm (polarUnitNormal (T.vertex i)) (T.faceNormal f) = 0 :=
  lorentzForm_polarUnitNormal_eq_zero_of_mem_kleinHyperplane (T.vertex i)
    (T.vertex_mem_faceHyperplane i f hif)

/-- **Uniqueness of Kojima's polar truncation normal (up to sign)**: any unit spacelike normal
Lorentz-orthogonal to the three faces incident to vertex `i` equals `±polarUnitNormal (T.vertex i)`.
-/
theorem eq_polarUnitNormal_or_neg_of_orthogonal_faces (T : HyperidealTetrahedron) {i : Fin 4}
    {u : ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsSpacelikeUnit u)
    (horth : ∀ f : Fin 4, f ≠ i → lorentzForm u (T.faceNormal f) = 0) :
    u = polarUnitNormal (T.vertex i) ∨ u = -polarUnitNormal (T.vertex i) := by
  set p := polarUnitNormal (T.vertex i)
  have hp_unit : IsSpacelikeUnit p := isSpacelikeUnit_polarUnitNormal (T.vertex_mem_exterior i)
  have hp_neg : lorentzForm p (T.faceNormal i) < 0 := by
    dsimp only [p]; rw [polarUnitNormal_def, lf_smul_left]
    have h1 : 1 < ‖T.vertex i‖ := mem_kleinExterior.mp (T.vertex_mem_exterior i)
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith)))
      (T.vertex_interior_side i)
  set α : ℝ := lorentzForm u (T.faceNormal i)
  set β : ℝ := lorentzForm p (T.faceNormal i)
  have hzero : β • u - α • p = 0 :=
    eq_zero_of_lorentzForm_eq_zero_four T.linearIndependent_faceNormal fun f ↦ by
      rw [lf_sub_left, lf_smul_left, lf_smul_left]
      by_cases hfi : f = i
      · subst hfi; dsimp only [α, β]; ring
      · rw [horth f hfi, T.lorentzForm_polarUnitNormal_faceNormal_eq_zero (Ne.symm hfi)]; ring
  have hu_eq : u = (α / β) • p := by
    have h1 : β • u = α • p := sub_eq_zero.mp hzero
    calc u = β⁻¹ • (β • u) := by rw [smul_smul, inv_mul_cancel₀ hp_neg.ne, one_smul]
      _ = (α / β) • p := by rw [h1, smul_smul, div_eq_inv_mul]
  have hsq : (α / β) ^ 2 = 1 := by
    have h := isSpacelikeUnit_iff.mp hu
    rw [hu_eq, lf_smul_left, map_smul, smul_eq_mul, isSpacelikeUnit_iff.mp hp_unit, mul_one] at h
    nlinarith
  rcases sq_eq_one_iff.mp hsq with hr1 | hrm1
  · exact Or.inl (by rw [hu_eq, hr1, one_smul])
  · exact Or.inr (by rw [hu_eq, hrm1, neg_one_smul])

/-- **Oriented uniqueness of Kojima's polar truncation normal**: the unique unit spacelike normal
orthogonal to the three faces incident to `T.vertex i` that cuts off `T.vertex i`
(`0 < lorentzForm (1, T.vertex i) u`) is `polarUnitNormal (T.vertex i)`. -/
theorem eq_polarUnitNormal_of_orthogonal_faces (T : HyperidealTetrahedron) {i : Fin 4}
    {u : ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsSpacelikeUnit u)
    (horth : ∀ f : Fin 4, f ≠ i → lorentzForm u (T.faceNormal f) = 0)
    (hcut : 0 < lorentzForm ((1 : ℝ), T.vertex i) u) :
    u = polarUnitNormal (T.vertex i) := by
  rcases T.eq_polarUnitNormal_or_neg_of_orthogonal_faces hu horth with h | h
  · exact h
  · have hp_pos : 0 < lorentzForm ((1 : ℝ), T.vertex i) (polarUnitNormal (T.vertex i)) := by
      have hpos : 0 < ‖T.vertex i‖ ^ 2 - 1 := by
        nlinarith [mem_kleinExterior.mp (T.vertex_mem_exterior i)]
      rw [polarUnitNormal_def, map_smul, smul_eq_mul, lorentzForm_apply,
        real_inner_self_eq_norm_sq, one_mul]
      exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) hpos
    rw [h, map_neg] at hcut; linarith

/-! #### Untruncated and truncated Beltrami–Klein regions -/

/-- The intersection of the four face half-spaces of `T` equals `convexHull ℝ (Set.range T.vertex)`.
-/
theorem untruncatedKleinRegion_eq_convexHull (T : HyperidealTetrahedron) :
    (⋂ f : Fin 4, kleinHalfSpace (T.faceNormal f)) = convexHull ℝ (Set.range T.vertex) := by
  apply Subset.antisymm
  · intro x hx
    let V : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := fun i ↦ ((1 : ℝ), T.vertex i)
    have hdet : (normalCoordMatrix V).det ≠ 0 :=
      linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp T.linearIndependent_liftVertex
    let M : Matrix (Fin 4) (Fin 4) ℝ := (normalCoordMatrix V)ᵀ
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa [M] using hdet)
    let w : Fin 4 → ℝ := M⁻¹ *ᵥ ambientCoord ((1 : ℝ), x)
    have hmul : M *ᵥ w = ambientCoord ((1 : ℝ), x) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hcomb_vec : ∑ i : Fin 4, w i • V i = ((1 : ℝ), x) :=
      (ambientCoordEquiv 3).injective <| by
        rw [map_sum]; ext m
        simpa [M, Matrix.mulVec, dotProduct, normalCoordMatrix_apply, mul_comm] using
          congrFun hmul m
    have hsum_w : ∑ i : Fin 4, w i = 1 := by
      simpa [V, Prod.fst_sum] using congrArg Prod.fst hcomb_vec
    have hsum_x : ∑ i : Fin 4, w i • T.vertex i = x := by
      simpa [V, Prod.snd_sum] using congrArg Prod.snd hcomb_vec
    have hw_nonneg : ∀ f : Fin 4, 0 ≤ w f := fun f ↦ by
      have hxf : lorentzForm ((1 : ℝ), x) (T.faceNormal f) ≤ 0 :=
        mem_kleinHalfSpace.mp (mem_iInter.mp hx f)
      rw [lorentzForm_comm, ← hcomb_vec, map_sum] at hxf
      have hsingle : ∑ i : Fin 4, lorentzForm (T.faceNormal f) (w i • V i) =
          w f * lorentzForm ((1 : ℝ), T.vertex f) (T.faceNormal f) := by
        rw [Finset.sum_eq_single f]
        · rw [lorentzForm_comm]; exact lf_smul_left _ _ _
        · intro i _ hif
          rw [lorentzForm_comm, lf_smul_left,
            mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif), mul_zero]
        · intro hf; exact (hf (Finset.mem_univ f)).elim
      rw [hsingle] at hxf
      exact nonneg_of_mul_nonpos_left hxf (T.vertex_interior_side f)
    exact mem_convexHull_range_fintype_iff.mpr ⟨w, hw_nonneg, hsum_w, hsum_x⟩
  · refine convexHull_min ?_ (convex_iInter fun f ↦ convex_kleinHalfSpace (T.faceNormal f))
    rintro _ ⟨i, rfl⟩
    rw [mem_iInter]; intro f
    by_cases hif : i = f
    · subst hif; exact mem_kleinHalfSpace.mpr (T.vertex_interior_side i).le
    · exact kleinHyperplane_subset_kleinHalfSpace _ (T.vertex_mem_faceHyperplane i f hif)

/-- The **truncated Beltrami–Klein region** of `T`, cut out by the four face half-spaces and the
four polar vertex-truncation half-spaces. -/
noncomputable def truncatedKleinRegion (T : HyperidealTetrahedron) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋂ f : Fin 4, kleinHalfSpace (T.faceNormal f)) ∩
    (⋂ i : Fin 4, kleinHalfSpace (polarUnitNormal (T.vertex i)))

lemma truncatedKleinRegion_def (T : HyperidealTetrahedron) :
    T.truncatedKleinRegion =
      (⋂ f : Fin 4, kleinHalfSpace (T.faceNormal f)) ∩
        (⋂ i : Fin 4, kleinHalfSpace (polarUnitNormal (T.vertex i))) := by rfl

@[simp, grind =]
theorem mem_truncatedKleinRegion {T : HyperidealTetrahedron} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ T.truncatedKleinRegion ↔
      (∀ f : Fin 4, x ∈ kleinHalfSpace (T.faceNormal f)) ∧
        (∀ i : Fin 4, ⟪x, T.vertex i⟫_ℝ ≤ 1) := by
  simp only [truncatedKleinRegion_def, mem_inter_iff, mem_iInter,
    T.vertex_mem_exterior, mem_kleinHalfSpace_polarUnitNormal_iff]

/-- Equivalent convex-hull characterization of `T.truncatedKleinRegion`. -/
theorem truncatedKleinRegion_eq_convexHull_inter (T : HyperidealTetrahedron) :
    T.truncatedKleinRegion =
      convexHull ℝ (Set.range T.vertex) ∩
        (⋂ i : Fin 4, kleinHalfSpace (polarUnitNormal (T.vertex i))) := by
  rw [truncatedKleinRegion_def, T.untruncatedKleinRegion_eq_convexHull]

/-- `T.truncatedKleinRegion` is convex in `ℝ³`. -/
theorem convex_truncatedKleinRegion (T : HyperidealTetrahedron) :
    Convex ℝ T.truncatedKleinRegion :=
  (convex_iInter fun f ↦ convex_kleinHalfSpace (T.faceNormal f)).inter
    (convex_iInter fun i ↦ convex_kleinHalfSpace (polarUnitNormal (T.vertex i)))

/-- `T.truncatedKleinRegion` is compact in `ℝ³`. -/
theorem isCompact_truncatedKleinRegion (T : HyperidealTetrahedron) :
    IsCompact T.truncatedKleinRegion := by
  rw [T.truncatedKleinRegion_eq_convexHull_inter]
  exact ((Set.finite_range T.vertex).isCompact_convexHull ℝ).inter_right
    (isClosed_iInter fun i ↦ isClosed_kleinHalfSpace _)

/-- `T.truncatedKleinRegion` lies strictly inside the open Klein unit ball `Metric.ball 0 1`. -/
theorem truncatedKleinRegion_subset_ball (T : HyperidealTetrahedron) :
    T.truncatedKleinRegion ⊆ Metric.ball 0 1 := by
  intro x hx
  have hpol : ∀ i : Fin 4, ⟪x, T.vertex i⟫_ℝ ≤ 1 := (mem_truncatedKleinRegion.mp hx).2
  have hconv : x ∈ convexHull ℝ (Set.range T.vertex) := by
    rw [T.truncatedKleinRegion_eq_convexHull_inter] at hx; exact hx.1
  obtain ⟨w, hw_nonneg, hw_sum, hx_sum⟩ := mem_convexHull_range_fintype_iff.mp hconv
  have hxx_sum : ⟪x, x⟫_ℝ = ∑ i : Fin 4, w i * ⟪x, T.vertex i⟫_ℝ := by
    calc ⟪x, x⟫_ℝ = ⟪x, ∑ i : Fin 4, w i • T.vertex i⟫_ℝ := by rw [hx_sum]
      _ = ∑ i : Fin 4, w i * ⟪x, T.vertex i⟫_ℝ := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hnorm_le : ‖x‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, hxx_sum]
    calc ∑ i : Fin 4, w i * ⟪x, T.vertex i⟫_ℝ
        ≤ ∑ i : Fin 4, w i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpol i) (hw_nonneg i)
      _ = 1 := by simpa using hw_sum
  rw [mem_ball_zero_iff]
  by_contra hge
  have hnorm_eq : ‖x‖ = 1 :=
    le_antisymm ((sq_le_one_iff₀ (norm_nonneg x)).mp hnorm_le) (not_lt.mp hge)
  have hzero_sum : ∑ i : Fin 4, w i * (1 - ⟪x, T.vertex i⟫_ℝ) = 0 := by
    have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm_eq]; norm_num
    calc ∑ i : Fin 4, w i * (1 - ⟪x, T.vertex i⟫_ℝ)
        = ∑ i : Fin 4, w i - ∑ i : Fin 4, w i * ⟪x, T.vertex i⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by linarith
  have hterm_eq : ∀ i : Fin 4, 0 < w i → ⟪x, T.vertex i⟫_ℝ = 1 := fun i hwi ↦ by
    have hall : ∀ j ∈ Finset.univ, 0 ≤ w j * (1 - ⟪x, T.vertex j⟫_ℝ) := fun j _ ↦
      mul_nonneg (hw_nonneg j) (by linarith [hpol j])
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hall).mp hzero_sum i (Finset.mem_univ i)
    linarith [(mul_eq_zero.mp h0).resolve_left hwi.ne']
  obtain ⟨i, _, hwi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 4)), 0 < w i := by
    by_contra! hall; linarith [Finset.sum_nonpos hall]
  by_cases hwi1 : w i = 1
  · have hother : ∀ j : Fin 4, j ≠ i → w j = 0 := fun j hji ↦ by
      have hsub : w i + w j ≤ ∑ k : Fin 4, w k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        linarith [Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ.erase i).erase j) ↦ hw_nonneg k]
      linarith [hw_nonneg j]
    have hx_eq : x = T.vertex i := by
      rw [← hx_sum, Finset.sum_eq_single i]
      · rw [hwi1, one_smul]
      · intro j _ hji; rw [hother j hji, zero_smul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hgt : 1 < ‖T.vertex i‖ := mem_kleinExterior.mp (T.vertex_mem_exterior i)
    rw [← hx_eq, hnorm_eq] at hgt; exact lt_irrefl _ hgt
  · have herase := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have _hsum_univ : ∑ k ∈ (Finset.univ : Finset (Fin 4)), w k = 1 := hw_sum
    have _hsum_other : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by linarith
    have hle1 : w i ≤ 1 := by
      have hle := Finset.single_le_sum (fun k _ ↦ hw_nonneg k) (Finset.mem_univ i)
      linarith
    have hlt1 : w i < 1 := lt_of_le_of_ne hle1 hwi1
    obtain ⟨j, hj_mem, hwj⟩ : ∃ j ∈ Finset.univ.erase i, 0 < w j := by
      by_contra! hall; linarith [Finset.sum_nonpos hall]
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    obtain ⟨_, ⟨a, b, _, _, hab, rfl⟩, hy_ball⟩ := T.edge_meets_ball i j hji.symm
    have hxy : ⟪x, a • T.vertex i + b • T.vertex j⟫_ℝ = 1 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hterm_eq i hwi, hterm_eq j hwj]; linarith
    have hcs := abs_real_inner_le_norm x (a • T.vertex i + b • T.vertex j)
    rw [hxy, abs_one, hnorm_eq, one_mul] at hcs
    linarith [mem_ball_zero_iff.mp hy_ball]

/-- The topological interior of `T.truncatedKleinRegion` in `ℝ³` is nonempty. -/
theorem interior_truncatedKleinRegion_nonempty (T : HyperidealTetrahedron) :
    (interior T.truncatedKleinRegion).Nonempty := by
  let q01 := polarTruncationPoint (T.vertex 0) (T.vertex 1)
  let q10 := polarTruncationPoint (T.vertex 1) (T.vertex 0)
  let q23 := polarTruncationPoint (T.vertex 2) (T.vertex 3)
  let q32 := polarTruncationPoint (T.vertex 3) (T.vertex 2)
  let b : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (q01 + q10 + q23 + q32)
  have hq_lt : ∀ (i j k : Fin 4) (_hij : i ≠ j), k ≠ i →
      ⟪polarTruncationPoint (T.vertex i) (T.vertex j), T.vertex k⟫_ℝ < 1 := by
    intro i j k hij hki
    by_cases hkj : k = j
    · subst k
      exact inner_polarTruncationPoint_right_lt_one (T.vertex_mem_exterior i)
        (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
    · exact inner_polarTruncationPoint_lt_one_of_lt (T.vertex_mem_exterior i)
        (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
        (inner_lt_one_of_openSegment_meets_ball (T.vertex_mem_exterior i)
          (T.vertex_mem_exterior k) (T.edge_meets_ball i k (Ne.symm hki)))
        (inner_lt_one_of_openSegment_meets_ball (T.vertex_mem_exterior j)
          (T.vertex_mem_exterior k) (T.edge_meets_ball j k (Ne.symm hkj)))
  have hq_le : ∀ (i j k : Fin 4) (_hij : i ≠ j),
      ⟪polarTruncationPoint (T.vertex i) (T.vertex j), T.vertex k⟫_ℝ ≤ 1 := fun i j k hij ↦ by
    by_cases hki : k = i
    · subst k
      exact (inner_polarTruncationPoint_self (T.vertex_mem_exterior i)
        (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)).le
    · exact (hq_lt i j k hij hki).le
  have hb_pol : ∀ k : Fin 4, ⟪b, T.vertex k⟫_ℝ < 1 := fun k ↦ by
    dsimp only [b, q01, q10, q23, q32]
    rw [real_inner_smul_left, inner_add_left, inner_add_left, inner_add_left]
    have h01 := hq_le 0 1 k (by decide); have h10 := hq_le 1 0 k (by decide)
    have h23 := hq_le 2 3 k (by decide); have h32 := hq_le 3 2 k (by decide)
    by_cases hk0 : k = 0
    · subst k; linarith [hq_lt 2 3 0 (by decide) (by decide)]
    · linarith [hq_lt 0 1 k (by decide) hk0]
  have hq_face_le : ∀ (i j f : Fin 4) (_hij : i ≠ j),
      lorentzForm ((1 : ℝ), polarTruncationPoint (T.vertex i) (T.vertex j)) (T.faceNormal f) ≤ 0 :=
    fun i j f hij ↦ by
      obtain ⟨a, c, ha, hc, hac, hq⟩ := polarTruncationPoint_mem_openSegment
        (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
      have hcomb : ((1 : ℝ), polarTruncationPoint (T.vertex i) (T.vertex j)) =
          a • ((1 : ℝ), T.vertex i) + c • ((1 : ℝ), T.vertex j) :=
        Prod.ext (by simp [hac]) hq.symm
      rw [hcomb, lf_add_left, lf_smul_left, lf_smul_left]
      have hi : lorentzForm ((1 : ℝ), T.vertex i) (T.faceNormal f) ≤ 0 :=
        if hif : i = f then hif ▸ (T.vertex_interior_side f).le
        else (mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif)).le
      have hj : lorentzForm ((1 : ℝ), T.vertex j) (T.faceNormal f) ≤ 0 :=
        if hjf : j = f then hjf ▸ (T.vertex_interior_side f).le
        else (mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane j f hjf)).le
      nlinarith
  have hq_face_lt : ∀ (i j : Fin 4) (_hij : i ≠ j),
      lorentzForm ((1 : ℝ), polarTruncationPoint (T.vertex i) (T.vertex j)) (T.faceNormal i) < 0 :=
    fun i j hij ↦ by
      obtain ⟨a, c, ha, _, hac, hq⟩ := polarTruncationPoint_mem_openSegment
        (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
      have hcomb : ((1 : ℝ), polarTruncationPoint (T.vertex i) (T.vertex j)) =
          a • ((1 : ℝ), T.vertex i) + c • ((1 : ℝ), T.vertex j) :=
        Prod.ext (by simp [hac]) hq.symm
      rw [hcomb, lf_add_left, lf_smul_left, lf_smul_left,
        mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane j i hij.symm), mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg ha (T.vertex_interior_side i)
  have hb_face : ∀ f : Fin 4, lorentzForm ((1 : ℝ), b) (T.faceNormal f) < 0 := fun f ↦ by
    have hb1 : ((1 : ℝ), b) =
        (1 / 4 : ℝ) • (((1 : ℝ), q01) + ((1 : ℝ), q10) + ((1 : ℝ), q23) + ((1 : ℝ), q32)) :=
      Prod.ext (by norm_num) (by simp [b, smul_add])
    rw [hb1, lf_smul_left, lf_add_left, lf_add_left, lf_add_left]
    dsimp only [q01, q10, q23, q32]
    have h1 := hq_face_le 0 1 f (by decide); have h2 := hq_face_le 1 0 f (by decide)
    have h3 := hq_face_le 2 3 f (by decide); have h4 := hq_face_le 3 2 f (by decide)
    fin_cases f <;> dsimp only at h1 h2 h3 h4 ⊢
    · have hlt : lorentzForm ((1 : ℝ), q01) (T.faceNormal ⟨0, by decide⟩) < 0 :=
        hq_face_lt 0 1 (by decide)
      linarith
    · have hlt : lorentzForm ((1 : ℝ), q10) (T.faceNormal ⟨1, by decide⟩) < 0 :=
        hq_face_lt 1 0 (by decide)
      linarith
    · have hlt : lorentzForm ((1 : ℝ), q23) (T.faceNormal ⟨2, by decide⟩) < 0 :=
        hq_face_lt 2 3 (by decide)
      linarith
    · have hlt : lorentzForm ((1 : ℝ), q32) (T.faceNormal ⟨3, by decide⟩) < 0 :=
        hq_face_lt 3 2 (by decide)
      linarith
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋂ f : Fin 4, {x | lorentzForm ((1 : ℝ), x) (T.faceNormal f) < 0}) ∩
      (⋂ k : Fin 4, {x | ⟪x, T.vertex k⟫_ℝ < 1})
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_iInter_of_finite fun f ↦ ?_) (isOpen_iInter_of_finite fun k ↦ ?_)
    · have heq : {x : EuclideanSpace ℝ (Fin 3) | lorentzForm ((1 : ℝ), x) (T.faceNormal f) < 0} =
          {x | ⟪x, (T.faceNormal f).2⟫_ℝ - (T.faceNormal f).1 < 0} := by
        ext x; simp [lorentzForm_apply]
      rw [heq]
      exact isOpen_lt ((continuous_id.inner continuous_const).sub continuous_const) continuous_const
    · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hU_sub : U ⊆ T.truncatedKleinRegion := fun x hx ↦
    mem_truncatedKleinRegion.mpr
      ⟨fun f ↦ mem_kleinHalfSpace.mpr (mem_iInter.mp hx.1 f).le,
       fun k ↦ (mem_iInter.mp hx.2 k).le⟩
  exact ⟨b, interior_maximal hU_sub hU_open ⟨mem_iInter.mpr hb_face, mem_iInter.mpr hb_pol⟩⟩

/-- `T.truncatedKleinRegion` is nonempty. -/
theorem truncatedKleinRegion_nonempty (T : HyperidealTetrahedron) :
    T.truncatedKleinRegion.Nonempty :=
  T.interior_truncatedKleinRegion_nonempty.mono interior_subset

/-- The truncated Beltrami–Klein region of any hyperideal tetrahedron coincides with the
Lorentz-polar truncation cell of the convex hull of its four ultra-ideal vertices. -/
theorem truncatedKleinRegion_eq_polarTruncationCell (T : HyperidealTetrahedron) :
    T.truncatedKleinRegion =
      polarTruncationCell (convexHull ℝ (Set.range T.vertex)) T.vertex := by
  rw [T.truncatedKleinRegion_eq_convexHull_inter, polarTruncationCell_def]

/-! #### Polar truncation faces, side faces, interior, and frontier decomposition -/

section HyperidealFaces

open Function

private lemma kleinHyperplane_eq_inter_halfSpaces {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℝ × E) :
    kleinHyperplane u = kleinHalfSpace u ∩ kleinHalfSpace (-u) := by
  ext x
  simp only [mem_kleinHyperplane, mem_inter_iff, mem_kleinHalfSpace]
  have hneg : lorentzForm ((1 : ℝ), x) (-u) = -lorentzForm ((1 : ℝ), x) u := by
    simp [lorentzForm_apply, inner_neg_right]
    ring
  rw [hneg]
  constructor
  · intro h; exact ⟨h.le, by linarith⟩
  · rintro ⟨h1, h2⟩; linarith

private lemma convex_kleinHyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℝ × E) :
    Convex ℝ (kleinHyperplane u) := by
  rw [kleinHyperplane_eq_inter_halfSpaces]
  exact (convex_kleinHalfSpace u).inter (convex_kleinHalfSpace (-u))

private lemma isClosed_kleinHyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℝ × E) :
    IsClosed (kleinHyperplane u) := by
  rw [kleinHyperplane_eq_inter_halfSpaces]
  exact (isClosed_kleinHalfSpace u).inter (isClosed_kleinHalfSpace (-u))

private lemma norm_snd_faceNormal_pos (T : HyperidealTetrahedron) (f : Fin 4) :
    0 < ‖(T.faceNormal f).2‖ := by
  have hunit : lorentzForm (T.faceNormal f) (T.faceNormal f) = 1 :=
    T.isSpacelikeUnit_faceNormal f
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hunit
  have hsq : 1 ≤ ‖(T.faceNormal f).2‖ ^ 2 := by nlinarith [sq_nonneg (T.faceNormal f).1]
  nlinarith [norm_nonneg (T.faceNormal f).2, hsq]

/-- The `i`-th **polar truncation face** of a hyperideal tetrahedron `T`, given by intersecting
`T.truncatedKleinRegion` with the Beltrami–Klein polar hyperplane of `T.vertex i`. -/
noncomputable def hyperidealTruncationFace (T : HyperidealTetrahedron) (i : Fin 4) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  T.truncatedKleinRegion ∩ kleinHyperplane (polarUnitNormal (T.vertex i))

/-- Definitional expansion of `hyperidealTruncationFace`. -/
theorem hyperidealTruncationFace_def (T : HyperidealTetrahedron) (i : Fin 4) :
    hyperidealTruncationFace T i =
      T.truncatedKleinRegion ∩ kleinHyperplane (polarUnitNormal (T.vertex i)) := by rfl

/-- Membership in `hyperidealTruncationFace T i` is characterized by membership in
`T.truncatedKleinRegion` and saturation of the `i`-th polar inequality `⟪x, T.vertex i⟫_ℝ = 1`. -/
@[grind =]
theorem mem_hyperidealTruncationFace {T : HyperidealTetrahedron} {i : Fin 4}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hyperidealTruncationFace T i ↔
      x ∈ T.truncatedKleinRegion ∧ ⟪x, T.vertex i⟫_ℝ = 1 := by
  simp only [hyperidealTruncationFace_def, mem_inter_iff, T.vertex_mem_exterior i,
    mem_kleinHyperplane_polarUnitNormal_iff]

/-- The `f`-th **hexagonal side face** of a hyperideal tetrahedron `T`, given by intersecting
`T.truncatedKleinRegion` with the Beltrami–Klein face hyperplane of `T.faceNormal f`. -/
noncomputable def hyperidealSideFace (T : HyperidealTetrahedron) (f : Fin 4) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  T.truncatedKleinRegion ∩ kleinHyperplane (T.faceNormal f)

/-- Definitional expansion of `hyperidealSideFace`. -/
theorem hyperidealSideFace_def (T : HyperidealTetrahedron) (f : Fin 4) :
    hyperidealSideFace T f = T.truncatedKleinRegion ∩ kleinHyperplane (T.faceNormal f) := by rfl

/-- Membership in `hyperidealSideFace T f` is characterized by membership in
`T.truncatedKleinRegion` and vanishing of the Lorentzian pairing with `T.faceNormal f`. -/
@[grind =]
theorem mem_hyperidealSideFace {T : HyperidealTetrahedron} {f : Fin 4}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hyperidealSideFace T f ↔
      x ∈ T.truncatedKleinRegion ∧ lorentzForm ((1 : ℝ), x) (T.faceNormal f) = 0 := by
  simp only [hyperidealSideFace_def, mem_inter_iff, mem_kleinHyperplane]

/-- Every polar truncation face of a hyperideal tetrahedron is convex. -/
theorem convex_hyperidealTruncationFace (T : HyperidealTetrahedron) (i : Fin 4) :
    Convex ℝ (hyperidealTruncationFace T i) :=
  T.convex_truncatedKleinRegion.inter (convex_kleinHyperplane (polarUnitNormal (T.vertex i)))

/-- Every polar truncation face of a hyperideal tetrahedron is compact. -/
theorem isCompact_hyperidealTruncationFace (T : HyperidealTetrahedron) (i : Fin 4) :
    IsCompact (hyperidealTruncationFace T i) :=
  T.isCompact_truncatedKleinRegion.inter_right
    (isClosed_kleinHyperplane (polarUnitNormal (T.vertex i)))

/-- Every polar truncation face lies strictly inside the open Klein unit ball. -/
theorem hyperidealTruncationFace_subset_ball (T : HyperidealTetrahedron) (i : Fin 4) :
    hyperidealTruncationFace T i ⊆ Metric.ball 0 1 :=
  inter_subset_left.trans T.truncatedKleinRegion_subset_ball

/-- The polar truncation point along any edge `(i, j)` with `i ≠ j` belongs to the `i`-th polar
truncation face of `T`. -/
theorem polarTruncationPoint_mem_hyperidealTruncationFace (T : HyperidealTetrahedron)
    {i j : Fin 4} (hij : i ≠ j) :
    polarTruncationPoint (T.vertex i) (T.vertex j) ∈ hyperidealTruncationFace T i := by
  rw [mem_hyperidealTruncationFace]
  have hself : ⟪polarTruncationPoint (T.vertex i) (T.vertex j), T.vertex i⟫_ℝ = 1 :=
    inner_polarTruncationPoint_self (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
      (T.edge_meets_ball i j hij)
  refine ⟨mem_truncatedKleinRegion.mpr ⟨?_, ?_⟩, hself⟩
  · intro f
    have hseg : polarTruncationPoint (T.vertex i) (T.vertex j) ∈
        segment ℝ (T.vertex i) (T.vertex j) :=
      openSegment_subset_segment ℝ _ _ (polarTruncationPoint_mem_openSegment
        (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij))
    have hvi : T.vertex i ∈ kleinHalfSpace (T.faceNormal f) := by
      rw [mem_kleinHalfSpace]
      by_cases hif : i = f
      · exact hif ▸ (T.vertex_interior_side f).le
      · exact (mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif)).le
    have hvj : T.vertex j ∈ kleinHalfSpace (T.faceNormal f) := by
      rw [mem_kleinHalfSpace]
      by_cases hjf : j = f
      · exact hjf ▸ (T.vertex_interior_side f).le
      · exact (mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane j f hjf)).le
    exact (convex_kleinHalfSpace (T.faceNormal f)).segment_subset hvi hvj hseg
  · intro k
    by_cases hki : k = i
    · subst hki; exact hself.le
    · by_cases hkj : k = j
      · subst hkj
        exact (inner_polarTruncationPoint_right_lt_one (T.vertex_mem_exterior i)
          (T.vertex_mem_exterior k) (T.edge_meets_ball i k hij)).le
      · exact (inner_polarTruncationPoint_lt_one_of_lt (T.vertex_mem_exterior i)
          (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
          (inner_lt_one_of_openSegment_meets_ball (T.vertex_mem_exterior i)
            (T.vertex_mem_exterior k) (T.edge_meets_ball i k (Ne.symm hki)))
          (inner_lt_one_of_openSegment_meets_ball (T.vertex_mem_exterior j)
            (T.vertex_mem_exterior k) (T.edge_meets_ball j k (Ne.symm hkj)))).le

/-- Every polar truncation face of a hyperideal tetrahedron is nonempty. -/
theorem hyperidealTruncationFace_nonempty (T : HyperidealTetrahedron) (i : Fin 4) :
    (hyperidealTruncationFace T i).Nonempty := by
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  exact ⟨polarTruncationPoint (T.vertex i) (T.vertex (i + 1)),
    polarTruncationPoint_mem_hyperidealTruncationFace T hne⟩

/-- The four polar truncation faces of a hyperideal tetrahedron are pairwise disjoint. -/
theorem hyperidealTruncationFace_pairwiseDisjoint (T : HyperidealTetrahedron) :
    Pairwise (Disjoint on hyperidealTruncationFace T) := by
  intro i j hij
  change Disjoint (hyperidealTruncationFace T i) (hyperidealTruncationFace T j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hyperidealTruncationFace_subset_ball T i hxi
  have hultra : AreUltraparallelPolar (polarUnitNormal (T.vertex i))
      (polarUnitNormal (T.vertex j)) :=
    areUltraparallelPolar_polarUnitNormal_of_openSegment_meets_ball
      (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
  have hext : x ∈ kleinExterior (EuclideanSpace ℝ (Fin 3)) :=
    mem_kleinExterior_of_mem_inter_kleinHyperplane_of_areUltraparallelPolar hultra hxi.2 hxj.2
  rw [mem_ball_zero_iff] at hball
  rw [mem_kleinExterior] at hext
  linarith

/-- Every side face of a hyperideal tetrahedron is convex. -/
theorem convex_hyperidealSideFace (T : HyperidealTetrahedron) (f : Fin 4) :
    Convex ℝ (hyperidealSideFace T f) :=
  T.convex_truncatedKleinRegion.inter (convex_kleinHyperplane (T.faceNormal f))

/-- Every side face of a hyperideal tetrahedron is compact. -/
theorem isCompact_hyperidealSideFace (T : HyperidealTetrahedron) (f : Fin 4) :
    IsCompact (hyperidealSideFace T f) :=
  T.isCompact_truncatedKleinRegion.inter_right (isClosed_kleinHyperplane (T.faceNormal f))

/-- Every side face of a hyperideal tetrahedron lies strictly inside the open Klein unit ball. -/
theorem hyperidealSideFace_subset_ball (T : HyperidealTetrahedron) (f : Fin 4) :
    hyperidealSideFace T f ⊆ Metric.ball 0 1 :=
  inter_subset_left.trans T.truncatedKleinRegion_subset_ball

/-- A point belongs to the topological interior of `T.truncatedKleinRegion` if and only if all
four face-normal pairings are strictly negative and all four polar inner products are strictly
less than `1`. -/
theorem mem_interior_truncatedKleinRegion {T : HyperidealTetrahedron}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interior T.truncatedKleinRegion ↔
      (∀ f : Fin 4, lorentzForm ((1 : ℝ), x) (T.faceNormal f) < 0) ∧
        (∀ i : Fin 4, ⟪x, T.vertex i⟫_ℝ < 1) := by
  constructor
  · intro hxint
    have hxT : x ∈ T.truncatedKleinRegion := interior_subset hxint
    obtain ⟨hface_le, hpol_le⟩ := mem_truncatedKleinRegion.mp hxT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    refine ⟨fun f ↦ ?_, fun i ↦ ?_⟩
    · have hle : lorentzForm ((1 : ℝ), x) (T.faceNormal f) ≤ 0 :=
        mem_kleinHalfSpace.mp (hface_le f)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      set n := T.faceNormal f
      have hn2 : 0 < ‖n.2‖ := norm_snd_faceNormal_pos T f
      set t : ℝ := ε / (2 * ‖n.2‖)
      have ht : 0 < t := div_pos hε (by linarith)
      let y : EuclideanSpace ℝ (Fin 3) := x + t • n.2
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • n.2 := add_sub_cancel_left x (t • n.2)
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le]
        have hcalc : t * ‖n.2‖ = ε / 2 := by
          dsimp only [t]; field_simp
        linarith
      have hy_le : lorentzForm ((1 : ℝ), y) n ≤ 0 :=
        mem_kleinHalfSpace.mp
          ((mem_truncatedKleinRegion.mp (interior_subset (hball hy_ball))).1 f)
      have hy_val : lorentzForm ((1 : ℝ), y) n =
          lorentzForm ((1 : ℝ), x) n + t * ‖n.2‖ ^ 2 := by
        dsimp only [y]
        rw [lorentzForm_apply, lorentzForm_apply, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        ring
      have hpos : 0 < t * ‖n.2‖ ^ 2 := mul_pos ht (sq_pos_of_pos hn2)
      linarith
    · refine lt_of_le_of_ne (hpol_le i) fun heq ↦ ?_
      set v := T.vertex i
      have hv_norm : 0 < ‖v‖ := by
        have hgt : 1 < ‖v‖ := mem_kleinExterior.mp (T.vertex_mem_exterior i)
        linarith
      set t : ℝ := ε / (2 * ‖v‖)
      have ht : 0 < t := div_pos hε (by linarith)
      let y : EuclideanSpace ℝ (Fin 3) := x + t • v
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • v := add_sub_cancel_left x (t • v)
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le]
        have hcalc : t * ‖v‖ = ε / 2 := by
          dsimp only [t]; field_simp
        linarith
      have hy_le : ⟪y, v⟫_ℝ ≤ 1 :=
        (mem_truncatedKleinRegion.mp (interior_subset (hball hy_ball))).2 i
      have hy_val : ⟪y, v⟫_ℝ = ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2 := by
        dsimp only [y]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hpos : 0 < t * ‖v‖ ^ 2 := mul_pos ht (sq_pos_of_pos hv_norm)
      linarith
  · rintro ⟨hface_lt, hpol_lt⟩
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      (⋂ f : Fin 4, {y | lorentzForm ((1 : ℝ), y) (T.faceNormal f) < 0}) ∩
        (⋂ i : Fin 4, {y | ⟪y, T.vertex i⟫_ℝ < 1})
    have hU_open : IsOpen U := by
      refine IsOpen.inter (isOpen_iInter_of_finite fun f ↦ ?_)
        (isOpen_iInter_of_finite fun i ↦ ?_)
      · have heq :
            {y : EuclideanSpace ℝ (Fin 3) | lorentzForm ((1 : ℝ), y) (T.faceNormal f) < 0} =
              {y | ⟪y, (T.faceNormal f).2⟫_ℝ - (T.faceNormal f).1 < 0} := by
          ext y; simp [lorentzForm_apply]
        rw [heq]
        exact isOpen_lt
          ((continuous_id.inner continuous_const).sub continuous_const) continuous_const
      · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hU_sub : U ⊆ T.truncatedKleinRegion := fun y hy ↦
      mem_truncatedKleinRegion.mpr
        ⟨fun f ↦ mem_kleinHalfSpace.mpr (mem_iInter.mp hy.1 f).le,
         fun i ↦ (mem_iInter.mp hy.2 i).le⟩
    exact interior_maximal hU_sub hU_open ⟨mem_iInter.mpr hface_lt, mem_iInter.mpr hpol_lt⟩

/-- Every polar truncation face lies in the topological frontier of `T.truncatedKleinRegion`. -/
theorem hyperidealTruncationFace_subset_frontier (T : HyperidealTetrahedron) (i : Fin 4) :
    hyperidealTruncationFace T i ⊆ frontier T.truncatedKleinRegion := by
  intro x hx
  rw [mem_hyperidealTruncationFace] at hx
  rw [frontier, T.isCompact_truncatedKleinRegion.isClosed.closure_eq]
  refine ⟨hx.1, fun hxint ↦ ?_⟩
  have hlt := (mem_interior_truncatedKleinRegion.mp hxint).2 i
  linarith [hx.2]

/-- Every side face lies in the topological frontier of `T.truncatedKleinRegion`. -/
theorem hyperidealSideFace_subset_frontier (T : HyperidealTetrahedron) (f : Fin 4) :
    hyperidealSideFace T f ⊆ frontier T.truncatedKleinRegion := by
  intro x hx
  rw [mem_hyperidealSideFace] at hx
  rw [frontier, T.isCompact_truncatedKleinRegion.isClosed.closure_eq]
  refine ⟨hx.1, fun hxint ↦ ?_⟩
  have hlt := (mem_interior_truncatedKleinRegion.mp hxint).1 f
  linarith [hx.2]

/-- The topological frontier of `T.truncatedKleinRegion` is the exact union of its four hexagonal
side faces and its four triangular polar truncation faces. -/
theorem frontier_truncatedKleinRegion_eq_union_faces (T : HyperidealTetrahedron) :
    frontier T.truncatedKleinRegion =
      (⋃ f : Fin 4, hyperidealSideFace T f) ∪ (⋃ i : Fin 4, hyperidealTruncationFace T i) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [frontier, T.isCompact_truncatedKleinRegion.isClosed.closure_eq] at hx
    rcases hx with ⟨hxT, hxnotint⟩
    obtain ⟨hface_le, hpol_le⟩ := mem_truncatedKleinRegion.mp hxT
    by_contra hnot
    simp only [mem_union, mem_iUnion, mem_hyperidealSideFace, mem_hyperidealTruncationFace,
      not_or, not_exists, not_and] at hnot
    refine hxnotint (mem_interior_truncatedKleinRegion.mpr ⟨fun f ↦ ?_, fun i ↦ ?_⟩)
    · exact lt_of_le_of_ne (mem_kleinHalfSpace.mp (hface_le f)) (hnot.1 f hxT)
    · exact lt_of_le_of_ne (hpol_le i) (hnot.2 i hxT)
  · exact union_subset (iUnion_subset (hyperidealSideFace_subset_frontier T))
      (iUnion_subset (hyperidealTruncationFace_subset_frontier T))

/-- Permuting the vertices of a hyperideal tetrahedron leaves its truncated Beltrami–Klein region
invariant. -/
theorem truncatedKleinRegion_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4)) :
    (T.reindex σ).truncatedKleinRegion = T.truncatedKleinRegion := by
  ext x
  simp only [mem_truncatedKleinRegion, T.faceNormal_reindex, T.vertex_reindex]
  refine and_congr ?_ ?_
  · exact ⟨fun h f ↦ by simpa using h (σ.symm f), fun h f ↦ h (σ f)⟩
  · exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Permuting the vertices of a hyperideal tetrahedron reindexes its polar truncation faces
accordingly. -/
theorem hyperidealTruncationFace_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4))
    (i : Fin 4) :
    hyperidealTruncationFace (T.reindex σ) i = hyperidealTruncationFace T (σ i) := by
  ext x
  simp only [mem_hyperidealTruncationFace, truncatedKleinRegion_reindex, T.vertex_reindex]

/-- Permuting the vertices of a hyperideal tetrahedron reindexes its side faces accordingly. -/
theorem hyperidealSideFace_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4))
    (f : Fin 4) :
    hyperidealSideFace (T.reindex σ) f = hyperidealSideFace T (σ f) := by
  ext x
  simp only [mem_hyperidealSideFace, truncatedKleinRegion_reindex, T.faceNormal_reindex]

end HyperidealFaces

end HyperidealTetrahedron

end PaperLib.IdealTriangulation
