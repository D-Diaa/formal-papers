module

public import PaperLib.Geometry.Convex.PolygonWidth
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

import PaperLib.Geometry.Euclidean.ConeSurface.GeodesicPolygonShortcuts
import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere

/-!
# Minimum-Width Perimeter Lower Bound for Planar-Double Quasigeodesics

This module proves directly under standard Lean axioms that every simple closed quasigeodesic `Q`
on an intrinsic convex polyhedral sphere isometric to the metric double
`PolyhedralSurface.PlanarBodyDouble K₂` of a full-dimensional planar convex polytope `K₂` has
perimeter at least `2 * PaperLib.ConvexBody.minimumWidth K₂`.

Combining the 1-Lipschitz sheet-folding projection `PlanarBodyDouble K₂ → ℝ²`, the outward normal
fan of a strictly positively convex polygonal representation `K₂ = poly.hull ℝ`, the half-surface
Gauss--Bonnet curvature bounds, and the shortcut, Thales, and two-gap antipodal selection theorems
from `GeodesicPolygonShortcuts`, we obtain a completely elementary proof under standard Lean
axioms.

## Main results

* `PaperLib.PolyhedralSurface.two_mul_minimumWidth_le_perimeter_of_isometryEquiv_planarBodyDouble`

## References

* A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, American Mathematical
  Society, 1967.
* A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
  American Mathematical Society, 1973, Chapter II.
-/

public section

universe u

open Set Metric Topology EuclideanGeometry Complex
open scoped RealInnerProductSpace

namespace PaperLib

namespace PolyhedralSurface

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. 1-Lipschitz Folding Projection `PlanarBodyDouble K₂ → ℝ²` -/

private noncomputable def foldMap (K₂ : _root_.ConvexBody E2) :
    _root_.PolyhedralSurface.PlanarBodyDouble K₂ → E2 :=
  Metric.MetricGlue.lift
    (_root_.PolyhedralSurface.isometry_frontierToBody K₂)
    (_root_.PolyhedralSurface.isometry_frontierToBody K₂)
    (fun x : (K₂ : Set E2) ↦ x.1)
    (fun y : (K₂ : Set E2) ↦ y.1)
    (fun _ ↦ rfl)

private lemma foldMap_inl (K₂ : _root_.ConvexBody E2) (x : (K₂ : Set E2)) :
    foldMap K₂ (Metric.MetricGlue.inl
      (_root_.PolyhedralSurface.isometry_frontierToBody K₂)
      (_root_.PolyhedralSurface.isometry_frontierToBody K₂) x) = x.1 := by
  simp only [foldMap, Metric.MetricGlue.lift_inl]

private lemma foldMap_inr (K₂ : _root_.ConvexBody E2) (y : (K₂ : Set E2)) :
    foldMap K₂ (Metric.MetricGlue.inr
      (_root_.PolyhedralSurface.isometry_frontierToBody K₂)
      (_root_.PolyhedralSurface.isometry_frontierToBody K₂) y) = y.1 := by
  simp only [foldMap, Metric.MetricGlue.lift_inr]

private lemma dist_foldMap_le (K₂ : _root_.ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    (z₁ z₂ : _root_.PolyhedralSurface.PlanarBodyDouble K₂) :
    dist (foldMap K₂ z₁) (foldMap K₂ z₂) ≤ dist z₁ z₂ := by
  induction z₁ using Metric.MetricGlue.ind with
  | hl x =>
    induction z₂ using Metric.MetricGlue.ind with
    | hl x' =>
      rw [foldMap_inl, foldMap_inl, Metric.MetricGlue.dist_inl_inl]
      exact le_rfl
    | hr y =>
      rw [foldMap_inl, foldMap_inr, Metric.MetricGlue.dist_inl_inr]
      exact Metric.MetricGlue.le_seamDist fun a ↦
        dist_triangle x.1 (_root_.PolyhedralSurface.frontierToBody K₂ a).1 y.1
  | hr y =>
    induction z₂ using Metric.MetricGlue.ind with
    | hl x =>
      rw [foldMap_inr, foldMap_inl, Metric.MetricGlue.dist_inr_inl, dist_comm y.1 x.1]
      exact Metric.MetricGlue.le_seamDist fun a ↦
        dist_triangle x.1 (_root_.PolyhedralSurface.frontierToBody K₂ a).1 y.1
    | hr y' =>
      rw [foldMap_inr, foldMap_inr, Metric.MetricGlue.dist_inr_inr]
      exact le_rfl

/-! ### 2. Outward Normal Fan of a Strictly Positively Convex Polygon -/

private noncomputable def outNormal {m : ℕ} (poly : _root_.Polygon E2 m) (i : Fin m) : E2 :=
  let e : E2 := poly (finRotate m i) - poly i
  ‖e‖⁻¹ • WithLp.toLp 2 ![e 1, -e 0]

private lemma edge_sub_ne_zero {m : ℕ} {poly : _root_.Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin m) :
    poly (finRotate m i) - poly i ≠ 0 := by
  have hne : poly i ≠ poly (finRotate m i) := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
  exact sub_ne_zero.mpr hne.symm

private lemma planeToComplexL2_outNormal {m : ℕ} (poly : _root_.Polygon E2 m) (i : Fin m) :
    let z : ℂ := planeToComplexL2 (poly (finRotate m i) - poly i)
    planeToComplexL2 (outNormal poly i) = (-I) * (z / (‖z‖ : ℂ)) := by
  intro z
  dsimp only [outNormal]
  set e : E2 := poly (finRotate m i) - poly i
  have hnorm : ‖e‖ = ‖z‖ := (planeToComplexL2.norm_map e).symm
  rw [map_smul, Complex.real_smul, hnorm]
  have hrot : planeToComplexL2 (WithLp.toLp 2 ![e 1, -e 0]) = (-I) * z := by
    apply Complex.ext
    · simp only [planeToComplexL2_re, Matrix.cons_val_zero, Complex.mul_re, Complex.neg_re,
        Complex.I_re, zero_mul, Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg, z,
        planeToComplexL2_im, e]
    · simp only [planeToComplexL2_im, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.neg_im, Complex.I_im, neg_mul, one_mul,
        zero_add, z, planeToComplexL2_re, e]
  rw [hrot]
  push_cast
  ring

private lemma inner_outNormal_eq_neg_areaForm {m : ℕ} (poly : _root_.Polygon E2 m)
    (i : Fin m) (w : E2) :
    ⟪w, outNormal poly i⟫ =
      -‖poly (finRotate m i) - poly i‖⁻¹ *
        stdPlaneOrientation.areaForm (poly (finRotate m i) - poly i) w := by
  dsimp only [outNormal]
  rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    stdPlaneOrientation_areaForm_apply]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma mem_supportFace_outNormal_of_mem_segment {m : ℕ}
    {K₂ : _root_.ConvexBody E2} {poly : _root_.Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (i : Fin m)
    {x : E2} (hx : x ∈ segment ℝ (poly i) (poly (finRotate m i))) :
    x ∈ K₂.supportFace (InnerProductSpace.toDual ℝ E2 (outNormal poly i)) := by
  have hxK : x ∈ (K₂ : Set E2) := by
    rw [← hhull]
    exact (convex_convexHull ℝ _).segment_subset
      (_root_.Polygon.apply_mem_hull ℝ poly i)
      (_root_.Polygon.apply_mem_hull ℝ poly (finRotate m i)) hx
  have hdot_le : ∀ y ∈ (K₂ : Set E2), ⟪outNormal poly i, y⟫ ≤ ⟪outNormal poly i, poly i⟫ := by
    have hverts : ∀ j : Fin m, ⟪outNormal poly i, poly j⟫ ≤ ⟪outNormal poly i, poly i⟫ := by
      intro j
      have hsub : ⟪poly j - poly i, outNormal poly i⟫ ≤ 0 := by
        rw [inner_outNormal_eq_neg_areaForm]
        have harea : 0 ≤ stdPlaneOrientation.areaForm (poly (finRotate m i) - poly i)
            (poly j - poly i) := by
          by_cases hji : j = i
          · subst hji; simp
          · by_cases hjr : j = finRotate m i
            · rw [hjr, stdPlaneOrientation.areaForm_apply_self]
            · have hpos := (_root_.Polygon.isStrictlyPosConvex_iff.mp hconv).2 i j hji hjr
              rw [_root_.Polygon.mem_openEdgeHalfPlane_iff, _root_.Polygon.edgeVec_def,
                vsub_eq_sub, vsub_eq_sub] at hpos
              exact hpos.le
        have hinv : 0 ≤ ‖poly (finRotate m i) - poly i‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
        nlinarith
      rw [real_inner_comm (poly j) (outNormal poly i),
        real_inner_comm (poly i) (outNormal poly i)]
      linarith [inner_sub_left (𝕜 := ℝ) (poly j) (poly i) (outNormal poly i)]
    let f := InnerProductSpace.toDual ℝ E2 (outNormal poly i)
    have hsub : (K₂ : Set E2) ⊆ {y : E2 | f y ≤ f (poly i)} := by
      rw [← hhull, _root_.Polygon.hull_def, _root_.Polygon.vertexSet_def]
      refine convexHull_min ?_ ((convex_Iic (f (poly i))).linear_preimage f.toLinearMap)
      rintro _ ⟨j, rfl⟩
      simpa [f] using hverts j
    exact fun y hy ↦ by simpa [f] using hsub hy
  have hx_eq : ⟪outNormal poly i, x⟫ = ⟪outNormal poly i, poly i⟫ := by
    rcases hx with ⟨a, b, _, _, hab, rfl⟩
    have hedge : ⟪poly (finRotate m i) - poly i, outNormal poly i⟫ = 0 := by
      rw [inner_outNormal_eq_neg_areaForm, stdPlaneOrientation.areaForm_apply_self, mul_zero]
    have hsame : ⟪outNormal poly i, poly (finRotate m i)⟫ = ⟪outNormal poly i, poly i⟫ := by
      rw [real_inner_comm (poly (finRotate m i)) (outNormal poly i),
        real_inner_comm (poly i) (outNormal poly i)]
      linarith [inner_sub_left (𝕜 := ℝ) (poly (finRotate m i)) (poly i) (outNormal poly i)]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hsame]
    linear_combination hab * ⟪outNormal poly i, poly i⟫
  rw [K₂.mem_supportFace]
  refine ⟨hxK, le_antisymm (K₂.apply_le_supportFun _ hxK) ?_⟩
  rw [K₂.supportFun_le_iff]
  intro y hy
  simpa [InnerProductSpace.toDual_apply_apply, hx_eq] using hdot_le y hy

private lemma planeToComplexL2_outNormal_step {m : ℕ} {poly : _root_.Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin m) :
    let α : ℝ := Real.pi - (poly.map planeToComplexL2).interiorAngle i
    planeToComplexL2 (outNormal poly i) =
      planeToComplexL2 (outNormal poly ((finRotate m).symm i)) *
        Complex.exp ((α : ℂ) * I) := by
  intro α
  let p := (finRotate m).symm i
  have hpi : finRotate m p = i := Equiv.apply_symm_apply (finRotate m) i
  set zi : ℂ := planeToComplexL2 (poly (finRotate m i) - poly i)
  set zp : ℂ := planeToComplexL2 (poly i - poly p)
  have hzi : zi ≠ 0 := mt planeToComplexL2.map_eq_zero_iff.mp (edge_sub_ne_zero hconv i)
  have hzp : zp ≠ 0 := by
    have h := edge_sub_ne_zero hconv p
    rw [hpi] at h
    exact mt planeToComplexL2.map_eq_zero_iff.mp h
  have hout : (poly.map planeToComplexL2).outVec i = zi := by
    rw [_root_.Polygon.outVec_def, _root_.Polygon.map_apply, _root_.Polygon.map_apply, ← map_sub]
  have hin : (poly.map planeToComplexL2).inVec i = -zp := by
    rw [_root_.Polygon.inVec_def, _root_.Polygon.map_apply, _root_.Polygon.map_apply, ← map_sub]
    dsimp only [zp, p]
    rw [← map_neg, neg_sub]
  set θ : ℝ := (poly.map planeToComplexL2).interiorAngle i
  have hexp_θ : Complex.exp ((θ : ℂ) * I) = ((-zp) / zi) / (‖(-zp) / zi‖ : ℂ) := by
    rw [show θ = _root_.Polygon.ccwAngle zi (-zp) by
      rw [← hout, ← hin]; exact _root_.Polygon.interiorAngle_def _ _]
    exact _root_.Polygon.exp_ccwAngle_mul_I hzi (neg_ne_zero.mpr hzp)
  have hnorm_div : ‖(-zp) / zi‖ = ‖zp‖ / ‖zi‖ := by rw [norm_div, norm_neg]
  rw [hnorm_div] at hexp_θ
  have hni : (‖zi‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzi)
  have hnp : (‖zp‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzp)
  have hexp_α : Complex.exp ((α : ℂ) * I) = -(Complex.exp ((θ : ℂ) * I))⁻¹ := by
    dsimp only [α]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv,
      neg_one_mul]
  have hmul : (zp / (‖zp‖ : ℂ)) * Complex.exp ((α : ℂ) * I) = zi / (‖zi‖ : ℂ) := by
    rw [hexp_α, hexp_θ]
    push_cast
    field_simp [hzi, hzp, hni, hnp]
  have h1 := planeToComplexL2_outNormal poly i
  have h2 := planeToComplexL2_outNormal poly p
  dsimp only at h1 h2
  rw [hpi] at h2
  rw [h1, h2]
  change (-I) * (zi / (‖zi‖ : ℂ)) = (-I) * (zp / (‖zp‖ : ℂ)) * Complex.exp ((α : ℂ) * I)
  rw [mul_assoc, hmul]

/-! ### 3. Half-Surface Curvature Bounds and Opposite-Half Edge Crossings -/

private lemma sum_curvature_subset_posHalf_le
    {P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P)
    (S : Finset P) (hS : ∀ v ∈ S, v ∈ P.vertices ∧ v ∈ Q.posHalf ∧ v ∉ Q.carrier) :
    ∑ v ∈ S, P.curvature v ≤ 2 * Real.pi := by
  classical
  have hcurv_nn : ∀ v : P, 0 ≤ P.curvature v := fun v ↦ by
    rw [P.curvature_def]; linarith [P.coneAngle_le_two_pi v]
  let fpos : P → ℝ := fun v ↦
    if v ∈ Q.polygon.trace then Real.pi - Q.leftAngle v
    else if v ∈ Q.posHalf then P.curvature v else 0
  have hfpos_nn : ∀ v : P, 0 ≤ fpos v := fun v ↦ by
    dsimp only [fpos]
    split_ifs with h1 h2
    · linarith [Q.leftAngle_le_pi v h1]
    · exact hcurv_nn v
    · exact le_rfl
  have heq : ∑ v ∈ S, P.curvature v = ∑ v ∈ S, fpos v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases hS v hv with ⟨_, hpos, hnot⟩
    rw [Q.carrier_def] at hnot
    simp [fpos, hnot, hpos]
  rw [heq, ← Q.posHalf_gauss_bonnet]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ (hS v hv).1) fun v _ _ ↦ hfpos_nn v

private lemma sum_curvature_subset_negHalf_le
    {P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P)
    (S : Finset P) (hS : ∀ v ∈ S, v ∈ P.vertices ∧ v ∈ Q.negHalf ∧ v ∉ Q.carrier) :
    ∑ v ∈ S, P.curvature v ≤ 2 * Real.pi := by
  classical
  have hcurv_nn : ∀ v : P, 0 ≤ P.curvature v := fun v ↦ by
    rw [P.curvature_def]; linarith [P.coneAngle_le_two_pi v]
  let fpos : P → ℝ := fun v ↦
    if v ∈ Q.polygon.trace then Real.pi - Q.leftAngle v
    else if v ∈ Q.posHalf then P.curvature v else 0
  let fneg : P → ℝ := fun v ↦
    if v ∈ Q.polygon.trace then Real.pi - Q.rightAngle v
    else if v ∈ Q.negHalf then P.curvature v else 0
  have hfneg_nn : ∀ v : P, 0 ≤ fneg v := fun v ↦ by
    dsimp only [fneg]
    split_ifs with h1 h2
    · linarith [Q.rightAngle_le_pi v h1]
    · exact hcurv_nn v
    · exact le_rfl
  have hsum_add : ∀ v : P, fpos v + fneg v = P.curvature v := by
    intro v
    dsimp only [fpos, fneg]
    by_cases htr : v ∈ Q.polygon.trace
    · simp only [htr, ↓reduceIte]
      rw [P.curvature_def, ← Q.angle_sum v htr]
      ring
    · simp only [htr, ↓reduceIte]
      by_cases hp : v ∈ Q.posHalf
      · have hn : v ∉ Q.negHalf := fun hn ↦ htr (Q.inter_eq_trace ▸ ⟨hp, hn⟩)
        simp [hp, hn]
      · have hn : v ∈ Q.negHalf := by
          have hu : v ∈ Q.posHalf ∪ Q.negHalf := by rw [Q.union_eq_univ]; trivial
          exact hu.resolve_left hp
        simp [hp, hn]
  have hneg_gb : ∑ v ∈ P.vertices, fneg v = 2 * Real.pi := by
    have htot : (∑ v ∈ P.vertices, fpos v) + (∑ v ∈ P.vertices, fneg v) = 4 * Real.pi := by
      rw [← Finset.sum_add_distrib]
      simp [hsum_add, P.sum_curvature_vertices]
    linarith [Q.posHalf_gauss_bonnet]
  have heq : ∑ v ∈ S, P.curvature v = ∑ v ∈ S, fneg v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases hS v hv with ⟨_, hneg, hnot⟩
    rw [Q.carrier_def] at hnot
    simp [fneg, hnot, hneg]
  rw [heq, ← hneg_gb]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ (hS v hv).1) fun v _ _ ↦ hfneg_nn v

private lemma exists_edge_mem_carrier_of_opposite_halves
    {P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}}
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P)
    {γ : ℝ → P} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 ∈ Q.posHalf) (h1 : γ 1 ∈ Q.negHalf) :
    ∃ s ∈ Icc (0 : ℝ) 1, γ s ∈ Q.carrier := by
  by_contra hnot
  push Not at hnot
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hγ
  have hcov : γ '' Icc (0 : ℝ) 1 ⊆ Q.posHalf ∪ Q.negHalf := by
    rw [Q.union_eq_univ]; exact subset_univ _
  have hdisj : (γ '' Icc (0 : ℝ) 1) ∩ (Q.posHalf ∩ Q.negHalf) = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨s, hs, rfl⟩ hp hn
    have hc : γ s ∈ Q.carrier := by
      rw [Q.carrier_def, ← Q.inter_eq_trace]
      exact ⟨hp, hn⟩
    exact hnot s hs hc
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn
      Q.posHalf Q.negHalf Q.isClosed_posHalf Q.isClosed_negHalf hcov hdisj with hsub | hsub
  · have h1_pos : γ 1 ∈ Q.posHalf := hsub ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    have hc : γ 1 ∈ Q.carrier := by rw [Q.carrier_def, ← Q.inter_eq_trace]; exact ⟨h1_pos, h1⟩
    exact hnot 1 (right_mem_Icc.mpr zero_le_one) hc
  · have h0_neg : γ 0 ∈ Q.negHalf := hsub ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have hc : γ 0 ∈ Q.carrier := by rw [Q.carrier_def, ← Q.inter_eq_trace]; exact ⟨h0, h0_neg⟩
    exact hnot 0 (left_mem_Icc.mpr zero_le_one) hc

private lemma finRotate_eq_succ {k : ℕ} (i : Fin k) (hi : i.1 + 1 < k) :
    finRotate k i = ⟨i.1 + 1, hi⟩ := by
  apply Fin.ext
  have hc := Fin.coe_finRotate_eq_ite i
  have hne : i.1 + 1 ≠ k := by omega
  simpa [hne] using hc

private lemma finRotate_eq_zero {k : ℕ} (hk : 0 < k) (i : Fin k) (hi : i.1 + 1 = k) :
    finRotate k i = ⟨0, hk⟩ := by
  apply Fin.ext
  have hc := Fin.coe_finRotate_eq_ite i
  simpa [hi] using hc

/-! ### 4. Main Minimum-Width Perimeter Lower Bound Theorem -/

/-- **Minimum-Width Perimeter Lower Bound for Quasigeodesics on Doubly-Covered Planar Polytopes**
(A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
American Mathematical Society, 1973, Chapter II; A. D. Alexandrov and V. A. Zalgaller,
*Intrinsic Geometry of Surfaces*, American Mathematical Society, 1967):

On any intrinsic convex polyhedral sphere `P` isometric to `PlanarBodyDouble K₂` for a planar
convex polytope `K₂` with nonempty interior, every simple closed quasigeodesic `Q` has perimeter at
least `2 * PaperLib.ConvexBody.minimumWidth K₂`. -/
theorem two_mul_minimumWidth_le_perimeter_of_isometryEquiv_planarBodyDouble
    (K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}}
    (f : _root_.PolyhedralSurface.PlanarBodyDouble K₂ ≃ᵢ P)
    (Q : _root_.PolyhedralSurface.SimpleClosedQuasigeodesic P) :
    2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ Q.polygon.perimeter := by
  classical
  obtain ⟨m, poly, hconv, hhull, _, _⟩ :=
    K₂.exists_strictlyPosConvex_polygon_of_isPolytope hpoly hint
  have hm3 : 3 ≤ m := hconv.three_le
  have hm_pos : 0 < m := by omega
  let α : Fin m → ℝ := fun i ↦ Real.pi - (poly.map planeToComplexL2).interiorAngle i
  have hα_Ioo : ∀ i : Fin m, 0 < α i ∧ α i < Real.pi := fun i ↦ by
    have h := hconv.interiorAngle_mem_Ioo_pi i
    exact ⟨by dsimp [α]; linarith [h.2], by dsimp [α]; linarith [h.1]⟩
  have hα_sum : ∑ i : Fin m, α i = 2 * Real.pi := by
    have h4 := hconv.sum_double_curvature_eq_four_pi
    have h2 : ∑ i : Fin m, 2 * α i = 4 * Real.pi := by
      convert h4 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α]
      ring
    rw [← Finset.mul_sum] at h2
    linarith
  let hi := _root_.PolyhedralSurface.isometry_frontierToBody K₂
  let vPt : Fin m → P := fun i ↦
    f (Metric.MetricGlue.inl hi hi ⟨poly i, hhull ▸ _root_.Polygon.apply_mem_hull ℝ poly i⟩)
  have hvPt_inj : Function.Injective vPt := by
    intro i j hij
    have h1 := (Metric.MetricGlue.isometry_inl hi hi).injective (f.injective hij)
    exact hconv.injective (congrArg Subtype.val h1)
  have hvPt_curv : ∀ i : Fin m, P.curvature (vPt i) = 2 * α i := by
    intro i
    rw [P.curvature_def,
      _root_.PolyhedralSurface.PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex
        K₂ hconv hhull f i]
    dsimp only [α]
    ring
  have hvPt_mem : ∀ i : Fin m, vPt i ∈ P.vertices := fun i ↦ by
    rw [P.mem_vertices_iff,
      _root_.PolyhedralSurface.PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex
        K₂ hconv hhull f i]
    linarith [(hconv.interiorAngle_mem_Ioo_pi i).2]
  let Supported : ℝ → Prop := fun θ ↦
    ∃ z ∈ Q.carrier,
      foldMap K₂ (f.symm z) ∈ K₂.supportFace (InnerProductSpace.toDual ℝ E2 (planarUnitVec θ))
  have hSup_per : ∀ θ : ℝ, Supported (θ + 2 * Real.pi) ↔ Supported θ := fun θ ↦ by
    simp only [Supported, planarUnitVec_add_two_pi]
  let iPrev0 : Fin m := (finRotate m).symm ⟨0, hm_pos⟩
  let zPrev0 : ℂ := planeToComplexL2 (outNormal poly iPrev0)
  have hzPrev0_norm : ‖zPrev0‖ = 1 := by
    dsimp only [zPrev0]
    rw [planeToComplexL2_outNormal]
    set e : ℂ := planeToComplexL2 (poly (finRotate m iPrev0) - poly iPrev0)
    have he : e ≠ 0 := mt planeToComplexL2.map_eq_zero_iff.mp (edge_sub_ne_zero hconv iPrev0)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg e), div_self (norm_ne_zero_iff.mpr he)]
  let ψ₀ : ℝ := zPrev0.arg
  let η : Fin (m + 1) → ℝ := fun r ↦
    ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), α j
  have hplane_unit : ∀ θ : ℝ, planeToComplexL2 (planarUnitVec θ) = Complex.exp ((θ : ℂ) * I) := by
    intro θ
    rw [planarUnitVec_def]
    apply Complex.ext
    · simp [planeToComplexL2_re, Complex.exp_ofReal_mul_I_re]
    · simp [planeToComplexL2_im, Complex.exp_ofReal_mul_I_im]
  have hunit_η_prev : ∀ k : ℕ, (hk : k ≤ m) →
      planarUnitVec (η ⟨k, Nat.lt_succ_of_le hk⟩) =
        outNormal poly (if hk0 : k = 0 then iPrev0 else ⟨k - 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      apply planeToComplexL2.injective
      rw [hplane_unit]
      have hη0 : η 0 = ψ₀ := by simp [η]
      change Complex.exp (((η 0 : ℝ) : ℂ) * I) = zPrev0
      rw [hη0]
      have hpol := Complex.norm_mul_exp_arg_mul_I zPrev0
      rw [hzPrev0_norm, Complex.ofReal_one, one_mul] at hpol
      exact hpol
    | succ k ih =>
      intro hk1
      have hkm : k < m := by omega
      let ik : Fin m := ⟨k, hkm⟩
      have hprev_eq :
          (finRotate m).symm ik = if hk0 : k = 0 then iPrev0 else ⟨k - 1, by omega⟩ := by
        split_ifs with hk0
        · subst hk0; rfl
        · apply (Equiv.symm_apply_eq (finRotate m)).mpr
          rw [finRotate_eq_succ ⟨k - 1, by omega⟩ (by dsimp; omega)]
          exact Fin.ext (by dsimp [ik]; omega)
      have hstep_η : η ⟨k + 1, Nat.lt_succ_of_le hk1⟩ =
          η ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk1)⟩ + α ik := by
        dsimp only [η]
        have hsplit :
            (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1) =
              insert ik (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ik]
          omega
        have hnot : ik ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < k) := by simp [ik]
        rw [hsplit, Finset.sum_insert hnot]
        ring
      have hstep_out := planeToComplexL2_outNormal_step hconv ik
      dsimp only at hstep_out
      apply planeToComplexL2.injective
      rw [hplane_unit, hstep_η, Complex.ofReal_add, add_mul, Complex.exp_add,
        ← hplane_unit, ih (Nat.le_of_succ_le hk1), ← hprev_eq, ← hstep_out]
      simp [ik]
  have hunit_castSucc : ∀ i : Fin m,
      planarUnitVec (η i.castSucc) = outNormal poly ((finRotate m).symm i) := by
    intro i
    have h := hunit_η_prev i.1 (Nat.le_of_lt i.2)
    have hprev : (finRotate m).symm i = if h0 : i.1 = 0 then iPrev0 else ⟨i.1 - 1, by omega⟩ := by
      split_ifs with h0
      · have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext h0
        rw [hi0]
      · apply (Equiv.symm_apply_eq (finRotate m)).mpr
        rw [finRotate_eq_succ ⟨i.1 - 1, by omega⟩ (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
    rw [hprev]
    exact h
  have hunit_succ : ∀ i : Fin m, planarUnitVec (η i.succ) = outNormal poly i := by
    intro i
    have h := hunit_η_prev (i.1 + 1) (Nat.succ_le_of_lt i.2)
    have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne0, ↓reduceDIte] at h
    have hidx1 : (⟨i.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt i.2)⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext rfl
    have hidx2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rw [hidx1, hidx2] at h
    exact h
  have hvertex_support : ∀ (i : Fin m) {θ : ℝ}, θ ∈ Icc (η i.castSucc) (η i.succ) →
      poly i ∈ K₂.supportFace (InnerProductSpace.toDual ℝ E2 (planarUnitVec θ)) := by
    intro i θ hθ
    have hη_diff : η i.succ - η i.castSucc = α i := by
      dsimp only [η]
      have hsplit :
          (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) =
            insert i (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by simp
      change (ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1), α j) -
        (ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), α j) = α i
      rw [hsplit, Finset.sum_insert hnot]
      ring
    have hsin_pos : 0 < Real.sin (α i) :=
      Real.sin_pos_of_pos_of_lt_pi (hα_Ioo i).1 (hα_Ioo i).2
    let c₁ : ℝ := Real.sin (η i.succ - θ) / Real.sin (α i)
    let c₂ : ℝ := Real.sin (θ - η i.castSucc) / Real.sin (α i)
    have hc₁_nn : 0 ≤ c₁ := div_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2], by linarith [hθ.1, hη_diff, (hα_Ioo i).2]⟩)
      hsin_pos.le
    have hc₂_nn : 0 ≤ c₂ := div_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, hη_diff, (hα_Ioo i).2]⟩)
      hsin_pos.le
    have hu_eq : planarUnitVec θ =
        c₁ • outNormal poly ((finRotate m).symm i) + c₂ • outNormal poly i := by
      have hraw := planarUnitVec_sin_comb (η i.castSucc) (η i.succ) θ
      rw [hη_diff, hunit_castSucc, hunit_succ] at hraw
      have hsc := congr_arg ((Real.sin (α i))⁻¹ • ·) hraw
      rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul] at hsc
      simpa [c₁, c₂, div_eq_inv_mul] using hsc.symm
    have hf1 : poly i ∈ K₂.supportFace
        (InnerProductSpace.toDual ℝ E2 (outNormal poly ((finRotate m).symm i))) := by
      have hseg : poly i ∈ segment ℝ (poly ((finRotate m).symm i))
          (poly (finRotate m ((finRotate m).symm i))) := by
        rw [Equiv.apply_symm_apply]
        exact right_mem_segment ℝ _ _
      exact mem_supportFace_outNormal_of_mem_segment hconv hhull ((finRotate m).symm i) hseg
    have hf2 : poly i ∈ K₂.supportFace (InnerProductSpace.toDual ℝ E2 (outNormal poly i)) :=
      mem_supportFace_outNormal_of_mem_segment hconv hhull i (left_mem_segment ℝ _ _)
    have hpK : poly i ∈ (K₂ : Set E2) := hhull ▸ _root_.Polygon.apply_mem_hull ℝ poly i
    rw [K₂.mem_supportFace]
    refine ⟨hpK, le_antisymm (K₂.apply_le_supportFun _ hpK) ?_⟩
    rw [K₂.supportFun_le_iff]
    intro y hy
    have hle1 : ⟪outNormal poly ((finRotate m).symm i), y⟫ ≤
        ⟪outNormal poly ((finRotate m).symm i), poly i⟫ := by
      have h1 := K₂.apply_le_supportFun
        (InnerProductSpace.toDual ℝ E2 (outNormal poly ((finRotate m).symm i))) hy
      have h2 := (K₂.mem_supportFace.mp hf1).2
      simpa [InnerProductSpace.toDual_apply_apply] using h1.trans h2.symm.le
    have hle2 : ⟪outNormal poly i, y⟫ ≤ ⟪outNormal poly i, poly i⟫ := by
      have h1 := K₂.apply_le_supportFun
        (InnerProductSpace.toDual ℝ E2 (outNormal poly i)) hy
      have h2 := (K₂.mem_supportFace.mp hf2).2
      simpa [InnerProductSpace.toDual_apply_apply] using h1.trans h2.symm.le
    simp only [InnerProductSpace.toDual_apply_apply, hu_eq, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    exact add_le_add (mul_le_mul_of_nonneg_left hle1 hc₁_nn) (mul_le_mul_of_nonneg_left hle2 hc₂_nn)
  let label : Fin m → Fin 3 := fun i ↦
    if vPt i ∈ Q.carrier then 0
    else if vPt i ∈ Q.posHalf then 1
    else 2
  have hlabel1_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ label i = 1), α i ≤ Real.pi := by
    let I1 := Finset.univ.filter (fun i : Fin m ↦ label i = 1)
    have hS : ∀ v ∈ I1.image vPt, v ∈ P.vertices ∧ v ∈ Q.posHalf ∧ v ∉ Q.carrier := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hli : label i = 1 := (Finset.mem_filter.mp hi).2
      have hnot : vPt i ∉ Q.carrier := fun hc ↦ by simp [label, hc] at hli
      have hpos : vPt i ∈ Q.posHalf := by
        by_contra hnp
        simp [label, hnot, hnp] at hli
      exact ⟨hvPt_mem i, hpos, hnot⟩
    have h2 : 2 * ∑ i ∈ I1, α i ≤ 2 * Real.pi := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ I1, 2 * α i = ∑ i ∈ I1, P.curvature (vPt i) :=
            Finset.sum_congr rfl fun i _ ↦ (hvPt_curv i).symm
        _ = ∑ v ∈ I1.image vPt, P.curvature v :=
            (Finset.sum_image fun a _ b _ h ↦ hvPt_inj h).symm
        _ ≤ 2 * Real.pi := sum_curvature_subset_posHalf_le Q (I1.image vPt) hS
    linarith
  have hlabel2_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ label i = 2), α i ≤ Real.pi := by
    let I2 := Finset.univ.filter (fun i : Fin m ↦ label i = 2)
    have hS : ∀ v ∈ I2.image vPt, v ∈ P.vertices ∧ v ∈ Q.negHalf ∧ v ∉ Q.carrier := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hli : label i = 2 := (Finset.mem_filter.mp hi).2
      have hnot : vPt i ∉ Q.carrier := fun hc ↦ by simp [label, hc] at hli
      have hnot_pos : vPt i ∉ Q.posHalf := fun hp ↦ by simp [label, hnot, hp] at hli
      have hneg : vPt i ∈ Q.negHalf := by
        have hu : vPt i ∈ Q.posHalf ∪ Q.negHalf := by rw [Q.union_eq_univ]; trivial
        exact hu.resolve_left hnot_pos
      exact ⟨hvPt_mem i, hneg, hnot⟩
    have h2 : 2 * ∑ i ∈ I2, α i ≤ 2 * Real.pi := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ I2, 2 * α i = ∑ i ∈ I2, P.curvature (vPt i) :=
            Finset.sum_congr rfl fun i _ ↦ (hvPt_curv i).symm
        _ = ∑ v ∈ I2.image vPt, P.curvature v :=
            (Finset.sum_image fun a _ b _ h ↦ hvPt_inj h).symm
        _ ≤ 2 * Real.pi := sum_curvature_subset_negHalf_le Q (I2.image vPt) hS
    linarith
  have hlabel0_sup : ∀ i : Fin m, label i = 0 → ∀ θ ∈ Icc (η i.castSucc) (η i.succ),
      Supported θ := by
    intro i hi θ hθ
    have hvc : vPt i ∈ Q.carrier := by
      by_contra hnot
      dsimp only [label] at hi
      simp only [hnot, ↓reduceIte] at hi
      split_ifs at hi <;> exact absurd hi (by decide)
    refine ⟨vPt i, hvc, ?_⟩
    have hfold : foldMap K₂ (f.symm (vPt i)) = poly i := by
      dsimp only [vPt]
      rw [f.symm_apply_apply, foldMap_inl]
    rw [hfold]
    exact hvertex_support i hθ
  have htrans_edge : ∀ i : Fin m, label i ≠ label (finRotate m i) → Supported (η i.succ) := by
    intro i hne
    by_cases h0 : label i = 0
    · exact hlabel0_sup i h0 (η i.succ) ⟨by
        dsimp only [η]
        have hsplit :
            (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) =
              insert i (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : i ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by simp
        change ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), α j ≤
          ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1), α j
        rw [hsplit, Finset.sum_insert hnot]
        linarith [(hα_Ioo i).1], le_rfl⟩
    · by_cases h0' : label (finRotate m i) = 0
      · have hvc : vPt (finRotate m i) ∈ Q.carrier := by
          by_contra hnot
          dsimp only [label] at h0'
          simp only [hnot, ↓reduceIte] at h0'
          split_ifs at h0' <;> exact absurd h0' (by decide)
        refine ⟨vPt (finRotate m i), hvc, ?_⟩
        have hfold : foldMap K₂ (f.symm (vPt (finRotate m i))) = poly (finRotate m i) := by
          dsimp only [vPt]
          rw [f.symm_apply_apply, foldMap_inl]
        rw [hfold, hunit_succ]
        exact mem_supportFace_outNormal_of_mem_segment hconv hhull i (right_mem_segment ℝ _ _)
      · let segPt : ℝ → E2 := fun s ↦ (1 - s) • poly i + s • poly (finRotate m i)
        have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, segPt s ∈ (K₂ : Set E2) := fun s hs ↦ by
          rw [← hhull]
          exact (convex_convexHull ℝ _).segment_subset
            (_root_.Polygon.apply_mem_hull ℝ poly i)
            (_root_.Polygon.apply_mem_hull ℝ poly (finRotate m i))
            ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
        let γ : ℝ → P := fun s ↦
          if hs : s ∈ Icc (0 : ℝ) 1 then
            f (Metric.MetricGlue.inl hi hi ⟨segPt s, hseg_mem s hs⟩)
          else vPt i
        have hγ_cont : ContinuousOn γ (Icc 0 1) := by
          have hcont_sub : Continuous (fun s : Icc (0 : ℝ) 1 ↦
              (⟨segPt s.1, hseg_mem s.1 s.2⟩ : (K₂ : Set E2))) := by
            refine Continuous.subtype_mk ?_ _
            exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          have hcont_all : Continuous (fun s : Icc (0 : ℝ) 1 ↦ γ s.1) := by
            have heq : (fun s : Icc (0 : ℝ) 1 ↦ γ s.1) =
                fun s : Icc (0 : ℝ) 1 ↦
                  f (Metric.MetricGlue.inl hi hi ⟨segPt s.1, hseg_mem s.1 s.2⟩) := by
              funext s
              simp only [γ, s.2, ↓reduceDIte]
            rw [heq]
            exact (f.isometry.continuous.comp
              (Metric.MetricGlue.isometry_inl hi hi).continuous).comp hcont_sub
          exact continuousOn_iff_continuous_domRestrict.mpr hcont_all
        have hγ0 : γ 0 = vPt i := by
          have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
          simp only [γ, h0I, ↓reduceDIte]
          congr 2
          apply Subtype.ext
          simp [segPt]
        have hγ1 : γ 1 = vPt (finRotate m i) := by
          have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
          simp only [γ, h1I, ↓reduceDIte]
          congr 2
          apply Subtype.ext
          simp [segPt]
        have hcases : (vPt i ∈ Q.posHalf ∧ vPt (finRotate m i) ∈ Q.negHalf) ∨
            (vPt i ∈ Q.negHalf ∧ vPt (finRotate m i) ∈ Q.posHalf) := by
          have h12 : ∀ j : Fin m, label j ≠ 0 →
              (label j = 1 ∧ vPt j ∈ Q.posHalf) ∨ (label j = 2 ∧ vPt j ∈ Q.negHalf) := by
            intro j hj0
            have hnot : vPt j ∉ Q.carrier := fun hc ↦ hj0 (by simp [label, hc])
            by_cases hp : vPt j ∈ Q.posHalf
            · exact Or.inl ⟨by simp [label, hnot, hp], hp⟩
            · have hn : vPt j ∈ Q.negHalf := by
                have hu : vPt j ∈ Q.posHalf ∪ Q.negHalf := by rw [Q.union_eq_univ]; trivial
                exact hu.resolve_left hp
              exact Or.inr ⟨by simp [label, hnot, hp], hn⟩
          rcases h12 i h0 with ⟨hl1, hp1⟩ | ⟨hl1, hn1⟩ <;>
            rcases h12 (finRotate m i) h0' with ⟨hl2, hp2⟩ | ⟨hl2, hn2⟩
          · exact False.elim (hne (hl1.trans hl2.symm))
          · exact Or.inl ⟨hp1, hn2⟩
          · exact Or.inr ⟨hn1, hp2⟩
          · exact False.elim (hne (hl1.trans hl2.symm))
        obtain ⟨s, hs, hγs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∈ Q.carrier := by
          rcases hcases with ⟨hp, hn⟩ | ⟨hn, hp⟩
          · exact exists_edge_mem_carrier_of_opposite_halves Q hγ_cont (hγ0 ▸ hp) (hγ1 ▸ hn)
          · let γrev : ℝ → P := fun t ↦ γ (1 - t)
            have hrev_cont : ContinuousOn γrev (Icc 0 1) :=
              hγ_cont.comp (continuous_const.sub continuous_id).continuousOn
                (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
            obtain ⟨t, ht, htc⟩ := exists_edge_mem_carrier_of_opposite_halves Q hrev_cont
              (by simpa [γrev, hγ1] using hp) (by simpa [γrev, hγ0] using hn)
            exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, htc⟩
        refine ⟨γ s, hγs, ?_⟩
        have hfold : foldMap K₂ (f.symm (γ s)) = segPt s := by
          simp only [γ, hs, ↓reduceDIte, f.symm_apply_apply, foldMap_inl]
        rw [hfold, hunit_succ]
        exact mem_supportFace_outNormal_of_mem_segment hconv hhull i
          ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
  obtain ⟨i₀, hi₀_sup⟩ : ∃ i₀ : Fin m, Supported (η i₀.castSucc) := by
    by_cases h0 : ∃ i : Fin m, label i = 0
    · rcases h0 with ⟨i, hi⟩
      refine ⟨i, hlabel0_sup i hi (η i.castSucc) ⟨le_rfl, ?_⟩⟩
      dsimp only [η]
      have hsplit :
          (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) =
            insert i (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by simp
      change ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), α j ≤
        ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1), α j
      rw [hsplit, Finset.sum_insert hnot]
      linarith [(hα_Ioo i).1]
    · push Not at h0
      have hnot_const : ∃ i : Fin m, label i ≠ label (finRotate m i) := by
        by_contra hall
        push Not at hall
        have hconst : ∀ k : ℕ, (hk : k < m) → label ⟨k, hk⟩ = label ⟨0, hm_pos⟩ := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk1
            have hstep := hall ⟨k, by omega⟩
            rw [finRotate_eq_succ ⟨k, by omega⟩ hk1] at hstep
            exact hstep.symm.trans (ih (by omega))
        have hzero0 := h0 ⟨0, hm_pos⟩
        generalize hl0 : label ⟨0, hm_pos⟩ = x
        fin_cases x
        · exact hzero0 hl0
        · have hall1 : (Finset.univ.filter fun i : Fin m ↦ label i = 1) = Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (hconst i.1 i.2).trans hl0
          rw [hall1, hα_sum] at hlabel1_sum
          linarith [Real.pi_pos]
        · have hall2 : (Finset.univ.filter fun i : Fin m ↦ label i = 2) = Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (hconst i.1 i.2).trans hl0
          rw [hall2, hα_sum] at hlabel2_sum
          linarith [Real.pi_pos]
      rcases hnot_const with ⟨i, hi_ne⟩
      have hsup_succ := htrans_edge i hi_ne
      refine ⟨finRotate m i, ?_⟩
      by_cases hi_lt : i.1 + 1 < m
      · have hrot := finRotate_eq_succ i hi_lt
        have heq : (finRotate m i).castSucc = i.succ := Fin.ext (by
          change (finRotate m i).1 = i.1 + 1; rw [hrot])
        rwa [heq]
      · have hi_last : i.1 + 1 = m := by omega
        rw [finRotate_eq_zero hm_pos i hi_last]
        have hηm : η i.succ = η (0 : Fin (m + 1)) + 2 * Real.pi := by
          have hall : (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) = Finset.univ := by
            ext j; simp [hi_last]
          have hemp : (Finset.univ.filter fun j : Fin m ↦ j.1 < 0) = ∅ := by
            ext j; simp
          change ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1), α j =
            (ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < 0), α j) + 2 * Real.pi
          rw [hall, hemp, Finset.sum_empty, add_zero, hα_sum]
        rw [hηm, hSup_per] at hsup_succ
        exact hsup_succ
  let shift : Fin m ≃ Fin m := {
    toFun := fun k ↦ ⟨(i₀.1 + k.1) % m, Nat.mod_lt _ hm_pos⟩
    invFun := fun j ↦ ⟨(j.1 + m - i₀.1) % m, Nat.mod_lt _ hm_pos⟩
    left_inv := fun k ↦ Fin.ext (by
      have hi0 := i₀.2
      have hk := k.2
      change ((i₀.1 + k.1) % m + m - i₀.1) % m = k.1
      by_cases h : i₀.1 + k.1 < m
      · rw [Nat.mod_eq_of_lt h, show i₀.1 + k.1 + m - i₀.1 = k.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hmod : (i₀.1 + k.1) % m = i₀.1 + k.1 - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show i₀.1 + k.1 - m + m - i₀.1 = k.1 by omega, Nat.mod_eq_of_lt hk])
    right_inv := fun j ↦ Fin.ext (by
      have hi0 := i₀.2
      have hj := j.2
      change (i₀.1 + (j.1 + m - i₀.1) % m) % m = j.1
      by_cases h : j.1 + m - i₀.1 < m
      · rw [Nat.mod_eq_of_lt h, show i₀.1 + (j.1 + m - i₀.1) = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · have hmod : (j.1 + m - i₀.1) % m = j.1 + m - i₀.1 - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show i₀.1 + (j.1 + m - i₀.1 - m) = j.1 by omega, Nat.mod_eq_of_lt hj])
  }
  let β : Fin m → ℝ := fun k ↦ α (shift k)
  let lbl : Fin m → Fin 3 := fun k ↦ label (shift k)
  let θ₀ : ℝ := η i₀.castSucc
  have hshift_angle : ∀ r : Fin (m + 1),
      (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), β j) =
        if h : i₀.1 + r.1 ≤ m then
          η ⟨i₀.1 + r.1, Nat.lt_succ_of_le h⟩
        else
          η ⟨i₀.1 + r.1 - m, by omega⟩ + 2 * Real.pi := by
    intro r
    rcases r with ⟨r, hr⟩
    induction r with
    | zero =>
      simp [θ₀, η]
    | succ r ih =>
      have hi0 := i₀.2
      have hrm : r < m := by omega
      let rk : Fin m := ⟨r, hrm⟩
      have hsplit :
          (Finset.univ.filter fun j : Fin m ↦ j.1 < r + 1) =
            insert rk (Finset.univ.filter fun j : Fin m ↦ j.1 < r) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, rk]
        omega
      have hnot : rk ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < r) := by simp [rk]
      have hstep :
          θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r + 1), β j =
            (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r), β j) + α (shift rk) := by
        rw [hsplit, Finset.sum_insert hnot]
        dsimp only [β]
        ring
      have hη_succ : ∀ s : Fin m,
          η ⟨s.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt s.2)⟩ = η s.castSucc + α s := by
        intro s
        dsimp only [η]
        have hsp :
            (Finset.univ.filter fun j : Fin m ↦ j.1 < s.1 + 1) =
              insert s (Finset.univ.filter fun j : Fin m ↦ j.1 < s.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hn : s ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < s.1) := by simp
        change ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < s.1 + 1), α j =
          (ψ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < s.1), α j) + α s
        rw [hsp, Finset.sum_insert hn]
        ring
      rw [hstep, ih (Nat.lt_of_succ_lt hr)]
      by_cases hle1 : i₀.1 + (r + 1) ≤ m
      · have hle0 : i₀.1 + r ≤ m := by omega
        simp only [hle0, hle1, ↓reduceDIte]
        have hs_eq : shift rk = ⟨i₀.1 + r, by omega⟩ := Fin.ext (by
          change (i₀.1 + r) % m = i₀.1 + r
          exact Nat.mod_eq_of_lt (by omega))
        rw [hs_eq]
        have hidx : (⟨i₀.1 + (r + 1), Nat.lt_succ_of_le hle1⟩ : Fin (m + 1)) =
            ⟨(i₀.1 + r) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        exact (hη_succ ⟨i₀.1 + r, by omega⟩).symm
      · simp only [hle1, ↓reduceDIte]
        by_cases hle0 : i₀.1 + r ≤ m
        · simp only [hle0, ↓reduceDIte]
          have heq_m : i₀.1 + r = m := by omega
          have hs_eq : shift rk = ⟨0, hm_pos⟩ := Fin.ext (by
            change (i₀.1 + r) % m = 0
            rw [heq_m, Nat.mod_self])
          have hηm : η ⟨i₀.1 + r, Nat.lt_succ_of_le hle0⟩ =
              η (0 : Fin (m + 1)) + 2 * Real.pi := by
            dsimp only [η]
            simp [heq_m, hα_sum]
          rw [hηm, hs_eq]
          have h1 := hη_succ ⟨0, hm_pos⟩
          change η ⟨1, by omega⟩ = η (0 : Fin (m + 1)) + α ⟨0, hm_pos⟩ at h1
          have hidx : (⟨i₀.1 + (r + 1) - m, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          linarith [h1]
        · simp only [hle0, ↓reduceDIte]
          have hs_eq : shift rk = ⟨i₀.1 + r - m, by omega⟩ := Fin.ext (by
            change (i₀.1 + r) % m = i₀.1 + r - m
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
          rw [hs_eq]
          have h1 := hη_succ ⟨i₀.1 + r - m, by omega⟩
          change η ⟨(i₀.1 + r - m) + 1, by omega⟩ =
            η ⟨i₀.1 + r - m, by omega⟩ + α ⟨i₀.1 + r - m, by omega⟩ at h1
          have hidx : (⟨i₀.1 + (r + 1) - m, by omega⟩ : Fin (m + 1)) =
              ⟨(i₀.1 + r - m) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          linarith [h1]
  have hβ_sum : ∑ k : Fin m, β k = 2 * Real.pi := by
    rw [← hα_sum]
    exact Equiv.sum_comp shift α
  have hβ_sum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ lbl k = 1), β k ≤ Real.pi := by
    refine le_trans (le_of_eq ?_) hlabel1_sum
    refine Finset.sum_bij (fun k _ ↦ shift k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ shift.injective h)
      (fun j hj ↦ ⟨shift.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [lbl] using (Finset.mem_filter.mp hj).2⟩, shift.apply_symm_apply j⟩)
      (fun _ _ ↦ rfl)
  have hβ_sum2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ lbl k = 2), β k ≤ Real.pi := by
    refine le_trans (le_of_eq ?_) hlabel2_sum
    refine Finset.sum_bij (fun k _ ↦ shift k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ shift.injective h)
      (fun j hj ↦ ⟨shift.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [lbl] using (Finset.mem_filter.mp hj).2⟩, shift.apply_symm_apply j⟩)
      (fun _ _ ↦ rfl)
  have hβ_zero : ∀ k : Fin m, lbl k = 0 →
      ∀ θ ∈ Icc (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), β j)
        (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1), β j),
        Supported θ := by
    intro k hk0 θ hθ
    have hL := hshift_angle k.castSucc
    have hR := hshift_angle k.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at hL hR
    by_cases h1 : i₀.1 + k.1 < m
    · have hle0 : i₀.1 + k.1 ≤ m := by omega
      have hle1 : i₀.1 + (k.1 + 1) ≤ m := by omega
      simp only [hle0, ↓reduceDIte] at hL
      simp only [hle1, ↓reduceDIte] at hR
      have hs : shift k = ⟨i₀.1 + k.1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
      have hθ' : θ ∈ Icc (η (shift k).castSucc) (η (shift k).succ) := by
        rw [hs]
        exact ⟨hL ▸ hθ.1, hR ▸ hθ.2⟩
      exact hlabel0_sup (shift k) hk0 θ hθ'
    · have hgt1 : ¬ (i₀.1 + (k.1 + 1) ≤ m) := by omega
      simp only [hgt1, ↓reduceDIte] at hR
      have hs : shift k = ⟨i₀.1 + k.1 - m, by omega⟩ := Fin.ext (by
        change (i₀.1 + k.1) % m = i₀.1 + k.1 - m
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
      have hL_eq : θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), β j =
          η (shift k).castSucc + 2 * Real.pi := by
        rw [hL]
        by_cases heq : i₀.1 + k.1 = m
        · have hle : i₀.1 + k.1 ≤ m := le_of_eq heq
          simp only [hle, ↓reduceDIte]
          have h0 : (shift k).castSucc = (0 : Fin (m + 1)) := Fin.ext (by rw [hs]; dsimp; omega)
          rw [h0]
          dsimp only [η]
          simp [heq, hα_sum]
        · have hgt : ¬ (i₀.1 + k.1 ≤ m) := by omega
          simp only [hgt, ↓reduceDIte]
          have hidx : (⟨i₀.1 + k.1 - m, by omega⟩ : Fin (m + 1)) = (shift k).castSucc :=
            Fin.ext (by rw [hs]; rfl)
          rw [hidx]
      have hR_eq : θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1), β j =
          η (shift k).succ + 2 * Real.pi := by
        rw [hR]
        have hidx : (⟨i₀.1 + (k.1 + 1) - m, by omega⟩ : Fin (m + 1)) = (shift k).succ :=
          Fin.ext (by rw [hs]; change i₀.1 + (k.1 + 1) - m = i₀.1 + k.1 - m + 1; omega)
        rw [hidx]
      have hθ' : θ - 2 * Real.pi ∈ Icc (η (shift k).castSucc) (η (shift k).succ) :=
        ⟨by linarith [hθ.1, hL_eq], by linarith [hθ.2, hR_eq]⟩
      have hsup' := hlabel0_sup (shift k) hk0 (θ - 2 * Real.pi) hθ'
      simpa using (hSup_per (θ - 2 * Real.pi)).mpr hsup'
  have hβ_trans : ∀ k : Fin m, (hk : k.1 + 1 < m) → lbl k ≠ lbl ⟨k.1 + 1, hk⟩ →
      Supported (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1), β j) := by
    intro k hk hne
    have hrot_shift : shift ⟨k.1 + 1, hk⟩ = finRotate m (shift k) := by
      apply Fin.ext
      have hc := Fin.coe_finRotate_eq_ite (shift k)
      change (i₀.1 + (k.1 + 1)) % m = (finRotate m (shift k)).1
      rw [hc]
      have hi0 := i₀.2
      have hk2 := k.2
      change (i₀.1 + (k.1 + 1)) % m =
        if (i₀.1 + k.1) % m + 1 = m then 0 else (i₀.1 + k.1) % m + 1
      by_cases h1 : i₀.1 + k.1 < m
      · rw [Nat.mod_eq_of_lt h1]
        split_ifs with h2
        · rw [show i₀.1 + (k.1 + 1) = m by omega, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      · have hmod : (i₀.1 + k.1) % m = i₀.1 + k.1 - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        split_ifs with h2
        · omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    have hne' : label (shift k) ≠ label (finRotate m (shift k)) := by
      rw [← hrot_shift]
      exact hne
    have hsup := htrans_edge (shift k) hne'
    have hR := hshift_angle k.succ
    simp only [Fin.val_succ] at hR
    rw [hR]
    by_cases h1 : i₀.1 + (k.1 + 1) ≤ m
    · simp only [h1, ↓reduceDIte]
      have hidx : (⟨i₀.1 + (k.1 + 1), Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) = (shift k).succ := by
        apply Fin.ext
        change i₀.1 + (k.1 + 1) = (i₀.1 + k.1) % m + 1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hidx]
      exact hsup
    · simp only [h1, ↓reduceDIte, hSup_per]
      have hidx : (⟨i₀.1 + (k.1 + 1) - m, by omega⟩ : Fin (m + 1)) = (shift k).succ := by
        apply Fin.ext
        change i₀.1 + (k.1 + 1) - m = (i₀.1 + k.1) % m + 1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hidx]
      exact hsup
  obtain ⟨φ, ⟨z₀, hz₀, hx₀⟩, hcase⟩ := exists_supported_antipode_or_small_gap hm3
    (fun k ↦ (hα_Ioo (shift k)).1) hβ_sum hβ_sum1 hβ_sum2 hSup_per hi₀_sup hβ_zero hβ_trans
  rw [Q.carrier_def] at hz₀
  rcases hcase with ⟨z₁, hz₁, hx₁⟩ | ⟨θ₁, θ₂, h1, h2, hspan, ⟨z₁, hz₁, hx₁⟩, ⟨z₂, hz₂, hx₂⟩⟩
  · rw [Q.carrier_def] at hz₁
    have hwidth := two_mul_minimumWidth_le_of_antipodal hx₀ hx₁
    have hfold : dist (foldMap K₂ (f.symm z₀)) (foldMap K₂ (f.symm z₁)) ≤ dist z₀ z₁ :=
      (dist_foldMap_le K₂ _ _).trans (f.symm.isometry.dist_eq z₀ z₁).le
    have hshort := geodesicPolygon_two_mul_dist_le_perimeter Q.polygon hz₀ hz₁
    linarith
  · rw [Q.carrier_def] at hz₁ hz₂
    have hwidth := two_mul_minimumWidth_le_of_thales_triple h1 h2 hspan hx₀ hx₁ hx₂
    have hfold01 : dist (foldMap K₂ (f.symm z₀)) (foldMap K₂ (f.symm z₁)) ≤ dist z₀ z₁ :=
      (dist_foldMap_le K₂ _ _).trans (f.symm.isometry.dist_eq z₀ z₁).le
    have hfold12 : dist (foldMap K₂ (f.symm z₁)) (foldMap K₂ (f.symm z₂)) ≤ dist z₁ z₂ :=
      (dist_foldMap_le K₂ _ _).trans (f.symm.isometry.dist_eq z₁ z₂).le
    have hfold20 : dist (foldMap K₂ (f.symm z₂)) (foldMap K₂ (f.symm z₀)) ≤ dist z₂ z₀ :=
      (dist_foldMap_le K₂ _ _).trans (f.symm.isometry.dist_eq z₂ z₀).le
    have hshort := geodesicPolygon_triangle_le_perimeter Q.polygon hz₀ hz₁ hz₂
    linarith

end PolyhedralSurface

end PaperLib
