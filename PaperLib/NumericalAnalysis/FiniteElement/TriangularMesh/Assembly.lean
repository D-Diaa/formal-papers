/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Global $C^0$ Assembly, $P_1$ Vertex Hat Basis, and Edge Integral Cancellation

Reusable finite-element space and edge-cancellation calculus built on
`PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic`:

1. **Global $C^0$ assembly & $P_1$ vertex hat basis**:
   `FiniteElement.globalContinuousPiecewiseFun`, `FiniteElement.localVertexBaryCoord`, and
   `FiniteElement.p1VertexHat` (continuity on `SimplexSpline.triDomain F`, Kronecker delta on
   `SimplexSpline.triVertices F`, global partition of unity, and vanishing along boundary edges for
   interior vertices).
2. **Global edge integral cancellation**:
   `FiniteElement.sum_triEdge_eq_zero_of_interior_cancel`,
   `FiniteElement.sum_edgeIntegral_smul_outwardNormal_eq_zero`,
   `FiniteElement.sum_edgeIntegral_smul_tangent_eq_zero`,
   `FiniteElement.sum_edgeIntegral_inner_outwardNormal_eq_zero`,
   `FiniteElement.sum_edgeIntegral_inner_tangent_eq_zero`, and
   `FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `FiniteElement.globalContinuousPiecewiseFun`: global assembly of compatible local cell
  functions on a planar triangulation, extended by `0` outside the mesh domain.
* `FiniteElement.localVertexBaryCoord`: coordinate-free local affine $P_1$ function on a
  triangle associated to a vertex `v`.
* `FiniteElement.p1VertexHat`: global continuous piecewise-linear $P_1$ vertex hat basis function.

## Main results

* `FiniteElement.continuousOn_globalContinuousPiecewiseFun`: closed-cover continuity of assembled
  piecewise functions on finite triangulations.
* `FiniteElement.continuousOn_p1VertexHat`, `FiniteElement.p1VertexHat_apply_vertex`,
  `FiniteElement.sum_p1VertexHat_eq_one`,
  `FiniteElement.p1VertexHat_eq_zero_on_boundaryEdge_of_isInteriorVertex`: continuity, nodal
  Kronecker delta, global partition of unity, and boundary-edge vanishing at interior vertices.
* `FiniteElement.sum_triEdge_eq_zero_of_interior_cancel`,
  `FiniteElement.sum_edgeIntegral_smul_outwardNormal_eq_zero`,
  `FiniteElement.sum_edgeIntegral_smul_tangent_eq_zero`,
  `FiniteElement.sum_edgeIntegral_inner_outwardNormal_eq_zero`,
  `FiniteElement.sum_edgeIntegral_inner_tangent_eq_zero`,
  `FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero`: interior-edge cancellation identities
  for normal, tangent, flux, and tangential-derivative boundary integrals.

## References

* P. G. Ciarlet, *Basic error estimates for elliptic problems*, Handbook of Numerical Analysis,
  Vol. II, Elsevier, 1991, `doi:10.1016/s1570-8659(05)80039-0`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, Springer,
  2002, `doi:10.1007/978-1-4757-3658-8`.
* A. Ern and J.-L. Guermond, *Theory and Practice of Finite Elements*, Springer, 2004,
  `ISBN 978-1-4419-1918-2`.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, 2020,
  `doi:10.1007/978-3-030-56341-7`.
-/

public section

namespace FiniteElement

open Filter Set
open scoped InnerProductSpace Topology

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Global $C^0$ Assembly and $P_1$ Vertex Hat Basis -/

section PiecewiseContinuous

variable {ι E : Type*} [Zero E]

/-- Global piecewise function assembled from local cell functions `loc t` on `(F t).closedSimplex`,
extended by `0` outside `SimplexSpline.triDomain F`. -/
@[expose] noncomputable def globalContinuousPiecewiseFun
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (loc : ι → EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  @dite E (x ∈ SimplexSpline.triDomain F) (Classical.propDecidable _)
    (fun hx ↦ loc ((SimplexSpline.mem_triDomain_iff F).mp hx).choose x)
    (fun _ ↦ 0)

/-- Definitional unfolding of `globalContinuousPiecewiseFun`. -/
theorem globalContinuousPiecewiseFun_def
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (loc : ι → EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    globalContinuousPiecewiseFun F loc x =
      @dite E (x ∈ SimplexSpline.triDomain F) (Classical.propDecidable _)
        (fun hx ↦ loc ((SimplexSpline.mem_triDomain_iff F).mp hx).choose x)
        (fun _ ↦ 0) := rfl

/-- `globalContinuousPiecewiseFun` vanishes outside `SimplexSpline.triDomain F`. -/
theorem globalContinuousPiecewiseFun_of_notMem
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (loc : ι → EuclideanSpace ℝ (Fin 2) → E) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ SimplexSpline.triDomain F) :
    globalContinuousPiecewiseFun F loc x = 0 := by
  classical
  rw [globalContinuousPiecewiseFun_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- When `loc` agrees on pairwise intersections of closed simplices, `globalContinuousPiecewiseFun`
restricts identically to `loc t` on every `(F t).closedSimplex`. -/
theorem globalContinuousPiecewiseFun_eq_of_mem
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {loc : ι → EuclideanSpace ℝ (Fin 2) → E}
    (hcompat : ∀ t₁ t₂ x, x ∈ (F t₁).closedSimplex → x ∈ (F t₂).closedSimplex →
      loc t₁ x = loc t₂ x)
    (t : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F t).closedSimplex) :
    globalContinuousPiecewiseFun F loc x = loc t x := by
  have hxdom : x ∈ SimplexSpline.triDomain F := (SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩
  rw [globalContinuousPiecewiseFun_def]
  split_ifs
  exact hcompat _ t x ((SimplexSpline.mem_triDomain_iff F).mp hxdom).choose_spec hx

/-- Finite closed-cover continuity: if `loc` agrees on pairwise cell intersections and each `loc t`
is continuous on `(F t).closedSimplex`, then `globalContinuousPiecewiseFun F loc` is continuous on
`SimplexSpline.triDomain F`. -/
theorem continuousOn_globalContinuousPiecewiseFun [Finite ι] [TopologicalSpace E]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {loc : ι → EuclideanSpace ℝ (Fin 2) → E}
    (hcompat : ∀ t₁ t₂ x, x ∈ (F t₁).closedSimplex → x ∈ (F t₂).closedSimplex →
      loc t₁ x = loc t₂ x)
    (hcont : ∀ t : ι, ContinuousOn (loc t) (F t).closedSimplex) :
    ContinuousOn (globalContinuousPiecewiseFun F loc) (SimplexSpline.triDomain F) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι,
      ContinuousOn (globalContinuousPiecewiseFun F loc) (⋃ t ∈ s, (F t).closedSimplex) ∧
        IsClosed (⋃ t ∈ s, (F t).closedSimplex) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_empty]
    | insert a s _ha ih =>
      rw [Finset.set_biUnion_insert]
      have ha_cont : ContinuousOn (globalContinuousPiecewiseFun F loc) (F a).closedSimplex :=
        (hcont a).congr fun x hx ↦ globalContinuousPiecewiseFun_eq_of_mem hcompat a hx
      exact ⟨ha_cont.union_of_isClosed ih.1 (F a).isClosed_closedSimplex ih.2,
        (F a).isClosed_closedSimplex.union ih.2⟩
  have hdom : SimplexSpline.triDomain F = ⋃ t ∈ (Finset.univ : Finset ι), (F t).closedSimplex := by
    ext x; simp [SimplexSpline.mem_triDomain_iff]
  rw [hdom]
  exact (hfin Finset.univ).1

end PiecewiseContinuous

section P1VertexHat

/-- Coordinate-free local affine `P₁` function on `T` associated to vertex `v`: equal to
`barycentricCoord T i` when `T.points i = v`, and `0` when `v ∉ triVertexSet T`. -/
@[expose] noncomputable def localVertexBaryCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin 3, if T.points i = v then barycentricCoord T i else 0

/-- Definitional unfolding of `localVertexBaryCoord`. -/
theorem localVertexBaryCoord_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    localVertexBaryCoord T v =
      ∑ i : Fin 3, if T.points i = v then barycentricCoord T i else 0 := rfl

/-- Evaluating `localVertexBaryCoord T` at vertex `T.points j` recovers `barycentricCoord T j`. -/
@[simp, grind =]
theorem localVertexBaryCoord_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) : localVertexBaryCoord T (T.points j) = barycentricCoord T j := by
  rw [localVertexBaryCoord_def]
  simp only [T.independent.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `localVertexBaryCoord T v` vanishes identically when `v` is not a vertex of `T`. -/
theorem localVertexBaryCoord_of_notMem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∉ SimplexSpline.triVertexSet T) :
    localVertexBaryCoord T v = 0 := by
  rw [localVertexBaryCoord_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (h ▸ SimplexSpline.point_mem_triVertexSet T i) hv

/-- Nodal Kronecker delta property of `localVertexBaryCoord T v` on vertices of `T`. -/
theorem localVertexBaryCoord_apply_mem_triVertexSet
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ SimplexSpline.triVertexSet T) :
    localVertexBaryCoord T v w = if w = v then 1 else 0 := by
  obtain ⟨j, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hw
  by_cases hv : v ∈ SimplexSpline.triVertexSet T
  · obtain ⟨i, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hv
    rw [localVertexBaryCoord_points, barycentricCoord_apply_vertex]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, T.independent.injective.ne (Ne.symm hij)]
  · rw [localVertexBaryCoord_of_notMem T hv, FunLike.coe_zero, Pi.zero_apply]
    exact (ite_eq_right_iff.mpr fun h ↦
      absurd (h ▸ SimplexSpline.point_mem_triVertexSet T j) hv).symm

/-- Scaled gradient of `localVertexBaryCoord T v` equals `vertexOppositeOutwardNormalVec T v`. -/
theorem neg_abs_orientationDet_smul_affineGrad_localVertexBaryCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    (-|T.orientationDet|) • affineGrad (localVertexBaryCoord T v) =
      vertexOppositeOutwardNormalVec T v := by
  by_cases hv : v ∈ SimplexSpline.triVertexSet T
  · obtain ⟨i, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hv
    rw [localVertexBaryCoord_points, vertexOppositeOutwardNormalVec_points,
      oppositeOutwardNormalVec_def]
  · rw [localVertexBaryCoord_of_notMem T hv, affineGrad_zero, smul_zero,
      vertexOppositeOutwardNormalVec_of_notMem T hv]

private lemma localVertexBaryCoord_compat {ι : Type*}
    {F : ι → Affine.Triangle ℝ Vec2} (hF : SimplexSpline.IsConformalTriangulation F)
    (v : Vec2) (t₁ t₂ : ι) (x : Vec2) (hx₁ : x ∈ (F t₁).closedSimplex)
    (hx₂ : x ∈ (F t₂).closedSimplex) :
    localVertexBaryCoord (F t₁) v x = localVertexBaryCoord (F t₂) v x := by
  by_cases hne : t₁ = t₂
  · subst hne; rfl
  · have hmem : x ∈ (F t₁).closedSimplex ∩ (F t₂).closedSimplex := ⟨hx₁, hx₂⟩
    rcases hF t₁ t₂ hne with hemp | ⟨w, hw₁, hw₂, hw⟩ | ⟨a, b, hab₁, hab₂, hab⟩
    · rw [hemp] at hmem; exact False.elim hmem
    · have hx_eq : x = w := Set.mem_singleton_iff.mp (hw ▸ hmem)
      rw [hx_eq, localVertexBaryCoord_apply_mem_triVertexSet (F t₁) v hw₁,
        localVertexBaryCoord_apply_mem_triVertexSet (F t₂) v hw₂]
    · have ha := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hab₁
      have hb := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hab₂
      exact affineMap_eq_on_segment
        ((localVertexBaryCoord_apply_mem_triVertexSet (F t₁) v ha.1).trans
          (localVertexBaryCoord_apply_mem_triVertexSet (F t₂) v hb.1).symm)
        ((localVertexBaryCoord_apply_mem_triVertexSet (F t₁) v ha.2.1).trans
          (localVertexBaryCoord_apply_mem_triVertexSet (F t₂) v hb.2.1).symm)
        (hab ▸ hmem)

/-- Global piecewise-linear `P₁` hat basis function `φ_v` associated to a point `v` on a
triangulation `F`, equal to `barycentricCoord (F t) i` on `(F t).closedSimplex` when
`(F t).points i = v` and `0` on cells not containing `v` (and outside `triDomain F`). -/
@[expose] noncomputable def p1VertexHat {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  globalContinuousPiecewiseFun F (fun t y ↦ localVertexBaryCoord (F t) v y) x

/-- Definitional unfolding of `p1VertexHat`. -/
theorem p1VertexHat_def {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    p1VertexHat F v x =
      globalContinuousPiecewiseFun F (fun t y ↦ localVertexBaryCoord (F t) v y) x := rfl

/-- On any cell `(F t).closedSimplex` of a conformal triangulation, `p1VertexHat F v` agrees with
`localVertexBaryCoord (F t) v`. -/
theorem p1VertexHat_eq_localVertexBaryCoord {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (v : EuclideanSpace ℝ (Fin 2))
    (t : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F t).closedSimplex) :
    p1VertexHat F v x = localVertexBaryCoord (F t) v x :=
  globalContinuousPiecewiseFun_eq_of_mem (localVertexBaryCoord_compat hF v) t hx

/-- On `(F t).closedSimplex` with `(F t).points i = v`, `p1VertexHat F v x` equals
`barycentricCoord (F t) i x`. -/
theorem p1VertexHat_eq_barycentricCoord {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (t : ι) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F t).closedSimplex) :
    p1VertexHat F ((F t).points i) x = barycentricCoord (F t) i x := by
  rw [p1VertexHat_eq_localVertexBaryCoord hF _ t hx, localVertexBaryCoord_points]

/-- On `(F t).closedSimplex` with `v ∉ triVertexSet (F t)`, `p1VertexHat F v x = 0`. -/
theorem p1VertexHat_eq_zero_of_notMem_triVertexSet {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {v : EuclideanSpace ℝ (Fin 2)} {t : ι}
    (hv : v ∉ SimplexSpline.triVertexSet (F t)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (F t).closedSimplex) : p1VertexHat F v x = 0 := by
  rw [p1VertexHat_eq_localVertexBaryCoord hF v t hx, localVertexBaryCoord_of_notMem (F t) hv,
    FunLike.coe_zero, Pi.zero_apply]

/-- `p1VertexHat F v` vanishes outside `SimplexSpline.triDomain F`. -/
theorem p1VertexHat_of_notMem_triDomain {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ SimplexSpline.triDomain F) : p1VertexHat F v x = 0 :=
  globalContinuousPiecewiseFun_of_notMem F _ hx

/-- Nodal Kronecker delta property of `p1VertexHat` on all mesh vertices `w ∈ triVertices F`. -/
theorem p1VertexHat_apply_vertex {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (v : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ SimplexSpline.triVertices F) :
    p1VertexHat F v w = if w = v then 1 else 0 := by
  obtain ⟨t, hwt⟩ := (SimplexSpline.mem_triVertices_iff F).mp hw
  obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp hwt
  rw [p1VertexHat_eq_localVertexBaryCoord hF v t (hj ▸ (F t).point_mem_closedSimplex j),
    localVertexBaryCoord_apply_mem_triVertexSet (F t) v hwt]

/-- Nonnegativity of `p1VertexHat F v` everywhere on `ℝ²`. -/
theorem p1VertexHat_nonneg {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ p1VertexHat F v x := by
  rw [p1VertexHat_def, globalContinuousPiecewiseFun_def]
  split_ifs with hx
  · set t := ((SimplexSpline.mem_triDomain_iff F).mp hx).choose
    have hxt : x ∈ (F t).closedSimplex := ((SimplexSpline.mem_triDomain_iff F).mp hx).choose_spec
    by_cases hvt : v ∈ SimplexSpline.triVertexSet (F t)
    · obtain ⟨i, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp hvt
      rw [localVertexBaryCoord_points]
      exact (mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg (F t)).mp hxt i
    · rw [localVertexBaryCoord_of_notMem (F t) hvt, FunLike.coe_zero, Pi.zero_apply]
  · exact le_rfl

/-- Global continuity of `p1VertexHat F v` on `SimplexSpline.triDomain F`. -/
theorem continuousOn_p1VertexHat {ι : Type*} [Finite ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (v : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (p1VertexHat F v) (SimplexSpline.triDomain F) :=
  continuousOn_globalContinuousPiecewiseFun (localVertexBaryCoord_compat hF v) fun t ↦
    (AffineMap.continuous_of_finiteDimensional (localVertexBaryCoord (F t) v)).continuousOn

/-- **Global `P₁` partition of unity**: on `SimplexSpline.triDomain F`, the vertex hat functions
sum to `1`. -/
theorem sum_p1VertexHat_eq_one {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ SimplexSpline.triDomain F) :
    ∑ v ∈ SimplexSpline.triVertices F, p1VertexHat F v x = 1 := by
  obtain ⟨t, hxt⟩ := (SimplexSpline.mem_triDomain_iff F).mp hx
  have hcongr : ∑ v ∈ SimplexSpline.triVertices F, p1VertexHat F v x =
      ∑ v ∈ SimplexSpline.triVertices F, localVertexBaryCoord (F t) v x :=
    Finset.sum_congr rfl fun v _ ↦ p1VertexHat_eq_localVertexBaryCoord hF v t hxt
  rw [hcongr]
  have hsub : SimplexSpline.triVertexSet (F t) ⊆ SimplexSpline.triVertices F := fun v hv ↦
    (SimplexSpline.mem_triVertices_iff F).mpr ⟨t, hv⟩
  rw [← Finset.sum_subset hsub (fun v _ hvn ↦ by
    rw [localVertexBaryCoord_of_notMem (F t) hvn, FunLike.coe_zero, Pi.zero_apply])]
  have himg : SimplexSpline.triVertexSet (F t) = Finset.univ.image (F t).points := by
    ext v; exact (SimplexSpline.mem_triVertexSet_iff_exists (F t)).trans (by simp [eq_comm])
  rw [himg, Finset.sum_image (fun i _ j _ hij ↦ (F t).independent.injective hij)]
  simp_rw [localVertexBaryCoord_points]
  exact sum_barycentricCoord (F t) x

/-- `p1VertexHat F v` vanishes on every mesh edge `s(a, b)` not containing `v`. -/
theorem p1VertexHat_eq_zero_on_edge_of_notMem {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {v a b : EuclideanSpace ℝ (Fin 2)}
    (he : s(a, b) ∈ SimplexSpline.triEdges F) (hv : v ∉ s(a, b))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    p1VertexHat F v x = 0 := by
  obtain ⟨t, het⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  have hseg := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ het
  have hav : a ≠ v := fun h ↦ hv (Sym2.mem_iff.mpr (Or.inl h.symm))
  have hbv : b ≠ v := fun h ↦ hv (Sym2.mem_iff.mpr (Or.inr h.symm))
  rw [p1VertexHat_eq_localVertexBaryCoord hF v t (hseg.2.2.2 hx)]
  exact affineMap_eq_on_segment (g := 0)
    ((localVertexBaryCoord_apply_mem_triVertexSet (F t) v hseg.1).trans (ite_eq_right hav))
    ((localVertexBaryCoord_apply_mem_triVertexSet (F t) v hseg.2.1).trans (ite_eq_right hbv)) hx

/-- At any interior vertex `v`, `p1VertexHat F v` vanishes identically on every boundary edge of
`F`. -/
theorem p1VertexHat_eq_zero_on_boundaryEdge_of_isInteriorVertex {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v a b : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v)
    (hb : IsBoundaryEdge F s(a, b)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    p1VertexHat F v x = 0 :=
  p1VertexHat_eq_zero_on_edge_of_notMem hF hb.mem_triEdges
    (fun hve ↦ not_isBoundaryEdge_and_isInteriorEdge F s(a, b)
      ⟨hb, hv.2 s(a, b) hb.mem_triEdges hve⟩) hx

end P1VertexHat

/-! ### 2. Global Edge Integral Cancellation -/

section GlobalEdgeCancellation

variable {ι : Type*} [Fintype ι]

/-- **Combinatorial global edge cancellation**: if local edge contributions `Φ t e` cancel across
every interior edge and vanish on every boundary edge, then summing over all `t : ι` and all three
edges of `F t` yields zero. -/
theorem sum_triEdge_eq_zero_of_interior_cancel {M : Type*} [AddCommGroup M]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (Φ : ι → Sym2 (EuclideanSpace ℝ (Fin 2)) → M)
    (hint : ∀ e, IsInteriorEdge F e → ∑ t ∈ edgeIncidentTriangles F e, Φ t e = 0)
    (hbdry : ∀ e, IsBoundaryEdge F e → ∀ t ∈ edgeIncidentTriangles F e, Φ t e = 0) :
    ∑ t : ι, ∑ i : Fin 3, Φ t s((F t).points (i + 1), (F t).points (i + 2)) = 0 := by
  classical
  have hinner : ∀ t : ι,
      ∑ i : Fin 3, Φ t s((F t).points (i + 1), (F t).points (i + 2)) =
      ∑ e ∈ SimplexSpline.triEdges F,
        if e ∈ SimplexSpline.triEdgeSet (F t) then Φ t e else 0 := fun t ↦ by
    rw [← Finset.sum_filter]
    have hfilt : (SimplexSpline.triEdges F).filter (fun e ↦ e ∈ SimplexSpline.triEdgeSet (F t)) =
        SimplexSpline.triEdgeSet (F t) := by
      ext e
      simp only [Finset.mem_filter, SimplexSpline.mem_triEdges_iff, and_iff_right_iff_imp]
      exact fun he ↦ ⟨t, he⟩
    have himg : SimplexSpline.triEdgeSet (F t) =
        Finset.univ.image (fun i : Fin 3 ↦ s((F t).points (i + 1), (F t).points (i + 2))) := by
      ext e
      simp only [mem_triEdgeSet_iff_exists_opposite, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hfilt, himg, Finset.sum_image (fun i _ j _ hij ↦ (opposite_edge_eq_iff (F t) i j).mp hij)]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun t ↦ e ∈ SimplexSpline.triEdgeSet (F t)) =
      edgeIncidentTriangles F e := by
    ext t; simp
  rw [hset]
  rcases isBoundaryEdge_or_isInteriorEdge_of_mem_triEdges hF he with hb | hi
  · exact Finset.sum_eq_zero fun t ht ↦ hbdry e hb t ht
  · exact hint e hi

/-- Orientation-reversal invariance of the `[0, 1]` parameterization integral along a segment. -/
theorem integral_lineMap_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : EuclideanSpace ℝ (Fin 2) → E) (u v : EuclideanSpace ℝ (Fin 2)) :
    (∫ s in (0 : ℝ)..1, φ (AffineMap.lineMap v u s)) =
      ∫ s in (0 : ℝ)..1, φ (AffineMap.lineMap u v s) := by
  have hline : ∀ s : ℝ, AffineMap.lineMap v u s = AffineMap.lineMap u v (1 - s) := fun s ↦ by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, sub_sub_cancel]
    abel
  simp_rw [hline]
  simpa using intervalIntegral.integral_comp_sub_left (fun s ↦ φ (AffineMap.lineMap u v s))
    (1 : ℝ) (a := (0 : ℝ)) (b := 1)

private lemma lineMap_mem_segment_of_mem_uIcc {u v : Vec2} {s : ℝ}
    (hs : s ∈ Set.uIcc (0 : ℝ) 1) : AffineMap.lineMap u v s ∈ segment ℝ u v := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

private lemma opposite_mem_triEdgeSet (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    s(T.points (i + 1), T.points (i + 2)) ∈ SimplexSpline.triEdgeSet T :=
  (mem_triEdgeSet_iff_exists_opposite T).mpr ⟨i, rfl⟩

private lemma integral_lineMap_eq_of_sym2_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Vec2 → E) {u₁ v₁ u₂ v₂ : Vec2} (h : s(u₁, v₁) = s(u₂, v₂)) :
    (∫ s in (0 : ℝ)..1, φ (AffineMap.lineMap u₁ v₁ s)) =
      ∫ s in (0 : ℝ)..1, φ (AffineMap.lineMap u₂ v₂ s) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · rfl
  · rw [h1, h2]; exact integral_lineMap_swap φ u₂ v₂

private lemma sum_oppositeEdge_eq_zero_of_cancel {M : Type*} [AddCommGroup M]
    {F : ι → Affine.Triangle ℝ Vec2} (hF : SimplexSpline.IsConformalTriangulation F)
    (ψ : ι → Fin 3 → M)
    (hint : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ i₁ i₂ : Fin 3,
      s((F t₁).points (i₁ + 1), (F t₁).points (i₁ + 2)) =
        s((F t₂).points (i₂ + 1), (F t₂).points (i₂ + 2)) →
      ψ t₁ i₁ + ψ t₂ i₂ = 0)
    (hbdry : ∀ t (i : Fin 3),
      IsBoundaryEdge F s((F t).points (i + 1), (F t).points (i + 2)) → ψ t i = 0) :
    ∑ t : ι, ∑ i : Fin 3, ψ t i = 0 := by
  classical
  let Φ : ι → Sym2 Vec2 → M := fun t e ↦
    ∑ i : Fin 3, if s((F t).points (i + 1), (F t).points (i + 2)) = e then ψ t i else 0
  have hΦ_opp : ∀ t (j : Fin 3),
      Φ t s((F t).points (j + 1), (F t).points (j + 2)) = ψ t j := fun t j ↦ by
    dsimp only [Φ]
    simp only [opposite_edge_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← hΦ_opp]
  refine sum_triEdge_eq_zero_of_interior_cancel hF Φ (fun e he ↦ ?_) (fun e he t ht ↦ ?_)
  · obtain ⟨t₁, t₂, hne, hpair⟩ := Finset.card_eq_two.mp he
    have ht₁ : e ∈ SimplexSpline.triEdgeSet (F t₁) :=
      (mem_edgeIncidentTriangles_iff F).mp (hpair ▸ Finset.mem_insert_self t₁ {t₂})
    have ht₂ : e ∈ SimplexSpline.triEdgeSet (F t₂) :=
      (mem_edgeIncidentTriangles_iff F).mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))
    obtain ⟨i₁, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₁)).mp ht₁
    obtain ⟨i₂, hi₂⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₂)).mp ht₂
    rw [hpair, Finset.sum_pair hne, hΦ_opp, ← hi₂, hΦ_opp]
    exact hint t₁ t₂ hne i₁ i₂ hi₂.symm
  · obtain ⟨i, rfl⟩ :=
      (mem_triEdgeSet_iff_exists_opposite (F t)).mp ((mem_edgeIncidentTriangles_iff F).mp ht)
    rw [hΦ_opp]
    exact hbdry t i he

/-- **Global edge cancellation for outward-normal-weighted scalar line integrals**: if `G t`
agrees across shared interior edges and vanishes on boundary edges, then summing the edge integrals
against `oppositeOutwardNormalVec (F t) i` over all triangles and edges yields `0`. -/
theorem sum_edgeIntegral_smul_outwardNormal_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, G t₁ x = G t₂ x)
    (hbdry : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t) →
      IsBoundaryEdge F s(u, v) → ∀ x ∈ segment ℝ u v, G t x = 0) :
    ∑ t : ι, ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)) •
          oppositeOutwardNormalVec (F t) i = 0 := by
  refine sum_oppositeEdge_eq_zero_of_cancel hF _ (fun t₁ t₂ hne i₁ i₂ hsym ↦ ?_)
    fun t i hbe ↦ ?_
  · set u := (F t₁).points (i₁ + 1)
    set v := (F t₁).points (i₁ + 2)
    have ht₁ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) := opposite_mem_triEdgeSet (F t₁) i₁
    have ht₂ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) :=
      hsym ▸ opposite_mem_triEdgeSet (F t₂) i₂
    have hint_eq : (∫ s in (0 : ℝ)..1,
          G t₂ (AffineMap.lineMap ((F t₂).points (i₂ + 1)) ((F t₂).points (i₂ + 2)) s)) =
        ∫ s in (0 : ℝ)..1, G t₁ (AffineMap.lineMap u v s) := by
      rw [integral_lineMap_eq_of_sym2_eq (G t₂) hsym.symm]
      exact intervalIntegral.integral_congr fun s hs ↦
        (hcont t₁ t₂ hne u v ht₁ ht₂ _ (lineMap_mem_segment_of_mem_uIcc hs)).symm
    rw [hint_eq, ← edgeOutwardNormalVec_opposite (F t₁) i₁,
      ← edgeOutwardNormalVec_opposite (F t₂) i₂, ← hsym, ← smul_add,
      edgeOutwardNormalVec_add_eq_zero_of_ne hF hne ht₁ ht₂, smul_zero]
  · have hzero : (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
        hbdry t _ _ (opposite_mem_triEdgeSet (F t) i) hbe _ (lineMap_mem_segment_of_mem_uIcc hs),
        intervalIntegral.integral_zero]
    rw [hzero, zero_smul]

/-- **Global edge cancellation for tangent-weighted scalar line integrals**. -/
theorem sum_edgeIntegral_smul_tangent_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, G t₁ x = G t₂ x)
    (hbdry : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t) →
      IsBoundaryEdge F s(u, v) → ∀ x ∈ segment ℝ u v, G t x = 0) :
    ∑ t : ι, ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)) •
          oppositeTangentVec (F t) i = 0 := by
  simp_rw [oppositeTangentVec_def, ← map_smul, ← map_sum]
  rw [sum_edgeIntegral_smul_outwardNormal_eq_zero hF G hcont hbdry, map_zero]

/-- **Global edge cancellation for normal flux integrals**: if `G` is continuous across interior
edges and vanishes on boundary edges, and `q` has continuous normal component across interior
edges, then the global sum of normal flux edge integrals vanishes. -/
theorem sum_edgeIntegral_inner_outwardNormal_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hG_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, G t₁ x = G t₂ x)
    (hG_bdry : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t) →
      IsBoundaryEdge F s(u, v) → ∀ x ∈ segment ℝ u v, G t x = 0)
    (hq_norm : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v,
        ⟪q t₁ x, edgeOutwardNormalVec (F t₁) s(u, v)⟫_ℝ +
          ⟪q t₂ x, edgeOutwardNormalVec (F t₂) s(u, v)⟫_ℝ = 0) :
    ∑ t : ι, ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
          ⟪q t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
            oppositeOutwardNormalVec (F t) i⟫_ℝ) = 0 := by
  refine sum_oppositeEdge_eq_zero_of_cancel hF _ (fun t₁ t₂ hne i₁ i₂ hsym ↦ ?_)
    fun t i hbe ↦ ?_
  · set u := (F t₁).points (i₁ + 1)
    set v := (F t₁).points (i₁ + 2)
    have ht₁ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) := opposite_mem_triEdgeSet (F t₁) i₁
    have ht₂ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) :=
      hsym ▸ opposite_mem_triEdgeSet (F t₂) i₂
    have hpt₂ : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        G t₂ (AffineMap.lineMap u v s) * ⟪q t₂ (AffineMap.lineMap u v s),
          oppositeOutwardNormalVec (F t₂) i₂⟫_ℝ =
        -(G t₁ (AffineMap.lineMap u v s) * ⟪q t₁ (AffineMap.lineMap u v s),
          oppositeOutwardNormalVec (F t₁) i₁⟫_ℝ) := fun s hs ↦ by
      have hx := lineMap_mem_segment_of_mem_uIcc (u := u) (v := v) hs
      have hG := hG_cont t₁ t₂ hne u v ht₁ ht₂ _ hx
      have hq := hq_norm t₁ t₂ hne u v ht₁ ht₂ _ hx
      rw [edgeOutwardNormalVec_opposite (F t₁) i₁, hsym,
        edgeOutwardNormalVec_opposite (F t₂) i₂] at hq
      rw [← hG]; linear_combination G t₁ (AffineMap.lineMap u v s) * hq
    rw [integral_lineMap_eq_of_sym2_eq
        (fun x ↦ G t₂ x * ⟪q t₂ x, oppositeOutwardNormalVec (F t₂) i₂⟫_ℝ) hsym.symm,
      intervalIntegral.integral_congr hpt₂, intervalIntegral.integral_neg, add_neg_cancel]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      simp only [hG_bdry t _ _ (opposite_mem_triEdgeSet (F t) i) hbe _
        (lineMap_mem_segment_of_mem_uIcc hs), zero_mul],
      intervalIntegral.integral_zero]

/-- **Global edge cancellation for tangential trace integrals**: if `G` is continuous across
interior edges and vanishes on boundary edges, and `q` has continuous tangential component across
interior edges, then the global sum of tangential edge integrals vanishes. -/
theorem sum_edgeIntegral_inner_tangent_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hG_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, G t₁ x = G t₂ x)
    (hG_bdry : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t) →
      IsBoundaryEdge F s(u, v) → ∀ x ∈ segment ℝ u v, G t x = 0)
    (hq_tang : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v,
        ⟪q t₁ x, edgeTangentVec (F t₁) s(u, v)⟫_ℝ +
          ⟪q t₂ x, edgeTangentVec (F t₂) s(u, v)⟫_ℝ = 0) :
    ∑ t : ι, ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
          ⟪q t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
            oppositeTangentVec (F t) i⟫_ℝ) = 0 := by
  simp_rw [oppositeTangentVec_def, ← EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ]
  refine sum_edgeIntegral_inner_outwardNormal_eq_zero hF G
    (fun t x ↦ EuclideanSpace.curl2Dₗᵢ (q t x)) hG_cont hG_bdry
    fun t₁ t₂ hne u v he₁ he₂ x hx ↦ ?_
  simp only [EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ, ← edgeTangentVec_def]
  exact hq_tang t₁ t₂ hne u v he₁ he₂ x hx

/-- Two functions `p₁, p₂` differentiable at `x ∈ segment ℝ u v` that agree on `segment ℝ u v` have
equal directional Fréchet derivative along `v - u`. -/
theorem fderiv_apply_sub_eq_of_eq_on_segment {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v x : EuclideanSpace ℝ (Fin 2)} (hagree : ∀ y ∈ segment ℝ u v, p₁ y = p₂ y)
    (hx : x ∈ segment ℝ u v) (hp₁ : DifferentiableAt ℝ p₁ x) (hp₂ : DifferentiableAt ℝ p₂ x) :
    fderiv ℝ p₁ x (v - u) = fderiv ℝ p₂ x (v - u) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s₀, hs₀, rfl⟩ := hx
  have hline_deriv : HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap u v s) (v - u) s₀ := by
    have hfun : (fun s : ℝ ↦ AffineMap.lineMap u v s) = fun s : ℝ ↦ s • (v - u) + u := by
      ext s
      rw [AffineMap.lineMap_apply_module]
      change ((1 - s) • u + s • v) _ = (s • (v - u) + u) _
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hfun]
    simpa [one_smul] using (HasDerivAt.smul_const (hasDerivAt_id s₀) (v - u)).add_const u
  have hd₁ : HasDerivWithinAt (fun s : ℝ ↦ p₁ (AffineMap.lineMap u v s))
      (fderiv ℝ p₁ (AffineMap.lineMap u v s₀) (v - u)) (Set.Icc 0 1) s₀ :=
    (hp₁.hasFDerivAt.comp_hasDerivAt s₀ hline_deriv).hasDerivWithinAt
  have hd₂ : HasDerivWithinAt (fun s : ℝ ↦ p₂ (AffineMap.lineMap u v s))
      (fderiv ℝ p₂ (AffineMap.lineMap u v s₀) (v - u)) (Set.Icc 0 1) s₀ :=
    (hp₂.hasFDerivAt.comp_hasDerivAt s₀ hline_deriv).hasDerivWithinAt
  have heq : Set.EqOn (fun s : ℝ ↦ p₂ (AffineMap.lineMap u v s))
      (fun s : ℝ ↦ p₁ (AffineMap.lineMap u v s)) (Set.Icc 0 1) := fun s hs ↦
    (hagree _ (by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩)).symm
  have hu_diff : UniqueDiffWithinAt ℝ (Set.Icc 0 1) s₀ := uniqueDiffOn_Icc zero_lt_one s₀ hs₀
  exact ((hd₁.congr heq (heq hs₀)).derivWithin hu_diff).symm.trans (hd₂.derivWithin hu_diff)

/-- **Global edge cancellation for tangential derivatives of edge-continuous scalar fields**: if
`G` is continuous across interior edges and vanishes on boundary edges, and `p t` is differentiable
and agrees across shared interior edges, then summing `∫ G_t · ∂_{τ_t} p_t` over all triangles and
edges yields `0`. -/
theorem sum_edgeIntegral_fderiv_tangent_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hG_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, G t₁ x = G t₂ x)
    (hG_bdry : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t) →
      IsBoundaryEdge F s(u, v) → ∀ x ∈ segment ℝ u v, G t x = 0)
    (hp_diff : ∀ t, ∀ x ∈ (F t).closedSimplex, DifferentiableAt ℝ (p t) x)
    (hp_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ u v, p t₁ x = p t₂ x) :
    ∑ t : ι, ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..1,
        G t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
          fderiv ℝ (p t) (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)
            (oppositeTangentVec (F t) i)) = 0 := by
  let q : ι → Vec2 → Vec2 := fun t x ↦
    WithLp.toLp 2 fun r : Fin 2 ↦ fderiv ℝ (p t) x (EuclideanSpace.single r 1)
  have hinner_q : ∀ t x (w : Vec2), ⟪q t x, w⟫_ℝ = fderiv ℝ (p t) x w := fun t x w ↦ by
    have hw : w = ∑ r : Fin 2, w r • EuclideanSpace.single r (1 : ℝ) := by
      have hs := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hs.symm
    conv_rhs => rw [hw, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [q, map_smul]
  simp_rw [← hinner_q]
  refine sum_edgeIntegral_inner_tangent_eq_zero hF G q hG_cont hG_bdry
    fun t₁ t₂ hne u v he₁ he₂ x hx ↦ ?_
  rw [hinner_q, hinner_q]
  have hx₁ := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.2 hx
  have hx₂ := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₂).2.2.2 hx
  obtain ⟨i₁, hi₁⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₁)).mp he₁
  have htau₁_col : ∃ c : ℝ, edgeTangentVec (F t₁) s(u, v) = c • (v - u) := by
    rw [← hi₁, edgeTangentVec_opposite, oppositeTangentVec_eq_sign_smul_sub]
    rcases Sym2.eq_iff.mp hi₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨|(F t₁).orientationDet| / (F t₁).orientationDet, rfl⟩
    · refine ⟨-(|(F t₁).orientationDet| / (F t₁).orientationDet), ?_⟩
      rw [neg_smul, ← smul_neg, neg_sub]
  obtain ⟨c, hc⟩ := htau₁_col
  have htau₂ : edgeTangentVec (F t₂) s(u, v) = -(c • (v - u)) := by
    rw [← hc]
    exact eq_neg_of_add_eq_zero_right (edgeTangentVec_add_eq_zero_of_ne hF hne he₁ he₂)
  rw [hc, htau₂, map_neg, map_smul, map_smul,
    fderiv_apply_sub_eq_of_eq_on_segment (hp_cont t₁ t₂ hne u v he₁ he₂) hx
      (hp_diff t₁ x hx₁) (hp_diff t₂ x hx₂),
    add_neg_cancel]

end GlobalEdgeCancellation

end FiniteElement
