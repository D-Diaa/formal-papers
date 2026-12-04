/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CochainOperators
public import PaperLib.Geometry.DiscreteDifferential.WhitneyFormGaussBonnet.BarycentricCochain
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral Descartes–Gauss–Bonnet Theorems on 2-Dimensional Simplicial Surfaces

This module develops Euclidean corner-angle geometry, intrinsic abstract angle-sum defects,
pseudomanifold edge-incidence bridges, and the polyhedral Descartes–Gauss–Bonnet theorem on finite
2-dimensional abstract simplicial complexes:

- **Intrinsic abstract triangle-angle formulation** (`abstractVertexConeAngleSum`,
  `abstractInteriorAngleDefect`, `abstractBoundaryGeodesicCurvature`, `abstractAngleDefectTotal`):
  holds for any assignment `α : K.RealizationCell 2 → Fin 3 → ℝ` with `∑ j, α t j = π`,
  specializing to embedded Euclidean meshes and covering intrinsic polyhedral surfaces.
  Here `AbstractSimplicialComplex ι` satisfies `∀ v : ι, {v} ∈ K` (`K.singleton_mem`), so the
  `0`-simplices of `K` are in canonical bijection with `ι` (`K.faceCount 0 = Fintype.card ι`);
  `abstractAngleDefectTotal` explicitly sums over all `0`-simplices `{v : ι | {v} ∈ K}` partitioned
  into interior and boundary ridge vertices.
- **Euclidean triangle corner angles and cone angles** (`triangleCornerAngle`, `vertexConeAngleSum`,
  `interiorAngleDefect`, `boundaryGeodesicCurvature`, `totalVertexCurvature`): corner angles via
  `EuclideanGeometry.angle`, the triangle angle-sum identity `∑ j, θ_{t,j} = π`, cone-angle
  conservation `∑_v θ_v = F π`, interior angle defects `K_v = 2π - θ_v`, and boundary geodesic
  curvatures `κ_v = π - θ_v`.
- **Pseudomanifold compatibility and Descartes–Gauss–Bonnet theorems**:
  `incidentTriangleCount_le_two_of_isWeakPseudomanifold` and
  `no_boundaryVertex_of_isClosedWeakPseudomanifold` bridge `AbstractSimplicialComplex`
  pseudomanifolds into combinatorial double counting; `descartesGaussBonnet_unconditional_defect`
  establishes `totalVertexCurvature = 2π χ(K) + π (E_bd - V_bd)`; and the headline theorem
  `descartesGaussBonnet_angleDefect_twoPiChi` bundles the bounded-surface identity (`deg_bd = 2`),
  the closed-surface corollary (`∑_v K_v = 2π χ(K)`), and the intrinsic `α`-assignment theorem.

All declarations use standard Lean axioms.

## Main declarations

In `PaperLib.Geometry.DiscreteDifferential.WhitneyFormGaussBonnet`:
- `abstractVertexConeAngleSum`, `abstractInteriorAngleDefect`,
  `abstractBoundaryGeodesicCurvature`, `abstractAngleDefectTotal`,
  `abstractAngleDefectTotal_eq_sum_add_sum`,
  `sum_abstractVertexConeAngleSum_eq_faceCount_mul_pi`.
- `triangleCornerAngle`, `sum_triangleCornerAngle_eq_pi`, `vertexConeAngleSum`,
  `sum_vertexConeAngleSum_eq_faceCount_mul_pi`, `interiorAngleDefect`,
  `boundaryGeodesicCurvature`, `totalVertexCurvature`,
  `totalVertexCurvature_eq_sum_add_sum`.
- `incidentTriangleCount_le_two_of_isWeakPseudomanifold`,
  `no_boundaryVertex_of_isClosedWeakPseudomanifold`,
  `boundaryVertexCount_eq_zero_of_isClosedWeakPseudomanifold`,
  `boundaryEdgeCount_eq_zero_of_isClosedWeakPseudomanifold`,
  `abstractAngleDefectTotal_eq_sum_of_isClosedWeakPseudomanifold`,
  `abstractAngleDefectTotal_unconditional_defect`,
  `abstractAngleDefectTotal_eq_twoPiChi`,
  `abstractInteriorAngleDefect_closed_eq_twoPiChi`,
  `totalVertexCurvature_eq_sum_of_isClosedWeakPseudomanifold`,
  `descartesGaussBonnet_unconditional_defect`,
  `descartesGaussBonnet_angleDefect_twoPiChi`.

## References

- A. I. Bobenko and Y. B. Suris, *Discrete Differential Geometry: Integrable Structure*,
  Graduate Studies in Mathematics, vol. 98, American Mathematical Society, 2008.
- W. Kühnel, *Differential Geometry: Curves - Surfaces - Manifolds*, 3rd ed.,
  Student Mathematical Library, vol. 77, American Mathematical Society, 2015.
- T. Regge, *General relativity without coordinates*, Il Nuovo Cimento 19 (1961), 558–571.
- U. Pinkall and K. Polthier, *Computing discrete minimal surfaces and their conjugates*,
  Experiment. Math. 2 (1993), 15–36.
-/

open scoped EuclideanGeometry RealInnerProductSpace PaperLib.AbstractSimplicialComplex

namespace PaperLib.Geometry.DiscreteDifferential.WhitneyFormGaussBonnet

open PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds (simplicialEulerChar
  incidentTriangleCount isBoundaryRidgeVertex boundaryVertexDegree boundaryEdgeCount
  boundaryVertexCount interiorVertexCount interiorVertexCount_def boundaryVertexCount_def
  boundaryEdgeCount_def isBoundaryRidge_two_iff_incidentTriangleCount_eq_one
  isInteriorRidge_two_iff_incidentTriangleCount_eq_two
  isBoundaryRidgeVertex_iff_exists_isBoundaryRidge
  combinatorial_surface_euler_doubleCount combinatorial_surface_euler_eq_two_mul_eulerChar)

/-! ### 1. Intrinsic abstract angle assignments and Euclidean triangle corner angles -/

section AbstractAngleDefects

variable {ι : Type*} [LinearOrder ι]

/-- Local index in `Fin 3` of a vertex `v` inside a `2`-cell `t : K.RealizationCell 2`. -/
private noncomputable def cellLocalVertexIdx {K : AbstractSimplicialComplex ι}
    (t : K.RealizationCell 2) {v : ι} (hv : v ∈ t.1.1) : Fin 3 := by
  classical
  have hmem : v ∈ Set.range t.vertexEmbedding := by
    have himg : Finset.image t.vertexEmbedding Finset.univ = t.1.1 := t.image_vertexEmbedding
    rw [← himg, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact Set.mem_range_self j
  exact Classical.choose hmem

private theorem vertexEmbedding_cellLocalVertexIdx {K : AbstractSimplicialComplex ι}
    (t : K.RealizationCell 2) {v : ι} (hv : v ∈ t.1.1) :
    t.vertexEmbedding (cellLocalVertexIdx t hv) = v := by
  classical
  have hmem : v ∈ Set.range t.vertexEmbedding := by
    have himg : Finset.image t.vertexEmbedding Finset.univ = t.1.1 := t.image_vertexEmbedding
    rw [← himg, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact Set.mem_range_self j
  exact Classical.choose_spec hmem

variable [Fintype ι]

/-- Sum of corner angles incident to vertex `v` for an abstract per-triangle angle assignment
`α : K.RealizationCell 2 → Fin 3 → ℝ`. -/
public noncomputable def abstractVertexConeAngleSum (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) : ℝ :=
  ∑ t : K.RealizationCell 2,
    if h : v ∈ t.1.1 then α t (cellLocalVertexIdx t h) else 0

/-- Pointwise evaluation of `abstractVertexConeAngleSum`: for each incident `2`-cell `t`, the sum
contributes `α t j` where `j : Fin 3` is the unique local vertex index of `v` in `t`. -/
public theorem abstractVertexConeAngleSum_apply (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) :
    abstractVertexConeAngleSum K α v =
      ∑ t : K.RealizationCell 2,
        ∑ j : Fin 3, if t.vertexEmbedding j = v then α t j else 0 := by
  unfold abstractVertexConeAngleSum
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (cellLocalVertexIdx t h)]
    · simp [vertexEmbedding_cellLocalVertexIdx t h]
    · intro j _ hj
      have hne : t.vertexEmbedding j ≠ v := fun heq ↦
        hj (t.vertexEmbedding.injective (heq.trans (vertexEmbedding_cellLocalVertexIdx t h).symm))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : t.vertexEmbedding j ≠ v := fun heq ↦ h (heq ▸ t.vertexEmbedding_mem j)
    simp [hne]

/-- Conservation of total cone angle across all vertices for any normalized abstract triangle
angle assignment `∀ t, ∑ j, α t j = π`: `∑_v θ_v = F π`. -/
public theorem sum_abstractVertexConeAngleSum_eq_faceCount_mul_pi
    (K : AbstractSimplicialComplex ι) (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hsum : ∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi) :
    ∑ v : ι, abstractVertexConeAngleSum K α v = (K.faceCount 2 : ℝ) * Real.pi := by
  unfold abstractVertexConeAngleSum
  rw [Finset.sum_comm]
  have hcell : ∀ t : K.RealizationCell 2,
      (∑ v : ι,
        if h : v ∈ t.1.1 then α t (cellLocalVertexIdx t h) else 0) =
      Real.pi := fun t ↦ by
    have hsub : (∑ v ∈ t.1.1,
          if h : v ∈ t.1.1 then α t (cellLocalVertexIdx t h) else 0) =
        ∑ v : ι,
          if h : v ∈ t.1.1 then α t (cellLocalVertexIdx t h) else 0 :=
      Finset.sum_subset (Finset.subset_univ t.1.1) fun v _ hv ↦ dite_eq_right hv
    have hcoe : (∑ v ∈ t.1.1,
          if h : v ∈ t.1.1 then α t (cellLocalVertexIdx t h) else 0) =
        ∑ v : {v : ι // v ∈ t.1.1},
          α t (cellLocalVertexIdx t v.2) := by
      rw [← Finset.sum_coe_sort t.1.1]
      exact Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ dite_eq_left hv
    have hbij : (∑ v : {v : ι // v ∈ t.1.1},
          α t (cellLocalVertexIdx t v.2)) =
        ∑ j : Fin 3, α t j := by
      refine Fintype.sum_bijective
        (fun v : {v : ι // v ∈ t.1.1} ↦ cellLocalVertexIdx t v.2)
        ?_ _ _ (fun _ ↦ rfl)
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun v₁ v₂ heq ↦ Subtype.ext ?_, by simp [Fintype.card_coe, t.2]⟩
      have heq' : cellLocalVertexIdx t v₁.2 = cellLocalVertexIdx t v₂.2 := heq
      calc v₁.1
          = t.vertexEmbedding (cellLocalVertexIdx t v₁.2) :=
            (vertexEmbedding_cellLocalVertexIdx t v₁.2).symm
        _ = t.vertexEmbedding (cellLocalVertexIdx t v₂.2) := by rw [heq']
        _ = v₂.1 := vertexEmbedding_cellLocalVertexIdx t v₂.2
    rw [← hsub, hcoe, hbij, hsum t]
  rw [Finset.sum_congr rfl fun t _ ↦ hcell t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, K.natCard_realizationCell_eq_faceCount]

/-- Intrinsic interior angle defect `K_v = 2π - θ_v` at vertex `v` for an abstract triangle
angle assignment `α`. -/
public noncomputable def abstractInteriorAngleDefect (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) : ℝ :=
  2 * Real.pi - abstractVertexConeAngleSum K α v

/-- Pointwise evaluation of `abstractInteriorAngleDefect`. -/
@[grind =]
public theorem abstractInteriorAngleDefect_apply (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) :
    abstractInteriorAngleDefect K α v = 2 * Real.pi - abstractVertexConeAngleSum K α v := by
  rfl

/-- Intrinsic boundary geodesic curvature `κ_v = π - θ_v` at vertex `v` for an abstract
triangle angle assignment `α`. -/
public noncomputable def abstractBoundaryGeodesicCurvature (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) : ℝ :=
  Real.pi - abstractVertexConeAngleSum K α v

/-- Pointwise evaluation of `abstractBoundaryGeodesicCurvature`. -/
@[grind =]
public theorem abstractBoundaryGeodesicCurvature_apply (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) (v : ι) :
    abstractBoundaryGeodesicCurvature K α v = Real.pi - abstractVertexConeAngleSum K α v := by
  rfl

/-- Total discrete Gaussian and boundary geodesic curvature
`∑_{v ∈ K⁰ \ ∂K} K_v + ∑_{v ∈ K⁰ ∩ ∂K} κ_v` over the `0`-simplices of `K` for an abstract
triangle angle assignment `α`. Since `K : AbstractSimplicialComplex ι` satisfies
`∀ v : ι, {v} ∈ K` (`K.singleton_mem`), every `v : ι` is an actual `0`-cell of `K`. -/
public noncomputable def abstractAngleDefectTotal (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ) : ℝ := by
  classical
  exact
    (∑ v : ι with {v} ∈ K ∧ ¬ isBoundaryRidgeVertex K v, abstractInteriorAngleDefect K α v) +
      ∑ v : ι with {v} ∈ K ∧ isBoundaryRidgeVertex K v, abstractBoundaryGeodesicCurvature K α v

/-- Decomposition of `abstractAngleDefectTotal` into the sum of interior angle defects over
non-boundary vertices plus the sum of boundary geodesic curvatures over boundary ridge vertices,
valid for any decidability instance on `isBoundaryRidgeVertex K`. -/
public theorem abstractAngleDefectTotal_eq_sum_add_sum (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ)
    [DecidablePred (fun v : ι ↦ isBoundaryRidgeVertex K v)] :
    abstractAngleDefectTotal K α =
      (∑ v : ι with ¬ isBoundaryRidgeVertex K v, abstractInteriorAngleDefect K α v) +
        ∑ v : ι with isBoundaryRidgeVertex K v, abstractBoundaryGeodesicCurvature K α v := by
  unfold abstractAngleDefectTotal
  refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨K.singleton_mem v, h⟩⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨K.singleton_mem v, h⟩⟩

omit [LinearOrder ι] in
private theorem interiorVertexCount_eq_filter (K : AbstractSimplicialComplex ι)
    [DecidablePred (fun v : ι ↦ isBoundaryRidgeVertex K v)] :
    interiorVertexCount K =
      (Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v).card := by
  rw [interiorVertexCount_def, show {v : ι | ¬ isBoundaryRidgeVertex K v} =
      ↑(Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v) from by
    ext v; simp, Set.ncard_coe_finset]

omit [LinearOrder ι] in
private theorem boundaryVertexCount_eq_filter (K : AbstractSimplicialComplex ι)
    [DecidablePred (fun v : ι ↦ isBoundaryRidgeVertex K v)] :
    boundaryVertexCount K =
      (Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v).card := by
  rw [boundaryVertexCount_def, show {v : ι | isBoundaryRidgeVertex K v} =
      ↑(Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v) from by
    ext v; simp, Set.ncard_coe_finset]

private theorem abstractAngleDefectTotal_eq_eulerCombo_mul_pi (K : AbstractSimplicialComplex ι)
    (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hsum : ∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi) :
    abstractAngleDefectTotal K α =
      (2 * (interiorVertexCount K : ℝ) + (boundaryVertexCount K : ℝ) -
        (K.faceCount 2 : ℝ)) * Real.pi := by
  classical
  rw [abstractAngleDefectTotal_eq_sum_add_sum]
  simp_rw [abstractInteriorAngleDefect_apply, abstractBoundaryGeodesicCurvature_apply,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsplit :
      (∑ v : ι with ¬ isBoundaryRidgeVertex K v, abstractVertexConeAngleSum K α v) +
        (∑ v : ι with isBoundaryRidgeVertex K v, abstractVertexConeAngleSum K α v) =
        ∑ v : ι, abstractVertexConeAngleSum K α v := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun v ↦ isBoundaryRidgeVertex K v) (fun v ↦ abstractVertexConeAngleSum K α v)
  have hVint : ((Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v).card : ℝ) =
      (interiorVertexCount K : ℝ) := by
    rw [interiorVertexCount_eq_filter]
  have hVbd : ((Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v).card : ℝ) =
      (boundaryVertexCount K : ℝ) := by
    rw [boundaryVertexCount_eq_filter]
  rw [hVint, hVbd]
  have hcone := sum_abstractVertexConeAngleSum_eq_faceCount_mul_pi K α hsum
  linear_combination -hsplit - hcone

end AbstractAngleDefects

section EuclideanCornerAngles

variable {ι P : Type*} [LinearOrder ι] [NormedAddCommGroup P] [InnerProductSpace ℝ P]

private lemma not_collinear_triangle_corners {f : Fin 3 → P} (hf : AffineIndependent ℝ f)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({f a, f b, f c} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne hab hac hbc).mp hf

/-- Interior corner angle of a `2`-cell `t` at its `j`-th vertex (`j : Fin 3`) under an
affinely independent embedding `emb : ι → P`. -/
public noncomputable def triangleCornerAngle (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (_hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) : ℝ :=
  ∠ (emb (t.vertexEmbedding (j + 1))) (emb (t.vertexEmbedding j))
    (emb (t.vertexEmbedding (j + 2)))

/-- Pointwise evaluation of `triangleCornerAngle`. -/
@[grind =]
public theorem triangleCornerAngle_apply (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) :
    triangleCornerAngle K emb hInd t j =
      ∠ (emb (t.vertexEmbedding (j + 1))) (emb (t.vertexEmbedding j))
        (emb (t.vertexEmbedding (j + 2))) := by
  rfl

/-- Every corner angle of an embedded `2`-cell is nonnegative. -/
public theorem triangleCornerAngle_nonneg (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) :
    0 ≤ triangleCornerAngle K emb hInd t j :=
  EuclideanGeometry.angle_nonneg _ _ _

/-- Every corner angle of an affinely independent embedded `2`-cell is strictly positive. -/
public theorem triangleCornerAngle_pos (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) :
    0 < triangleCornerAngle K emb hInd t j := by
  rw [triangleCornerAngle_apply]
  have hne1 : j + 1 ≠ j := by fin_cases j <;> decide
  have hne2 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have hne3 : j ≠ j + 2 := by fin_cases j <;> decide
  exact EuclideanGeometry.angle_pos_of_not_collinear
    (not_collinear_triangle_corners (hInd t) hne1 hne2 hne3)

/-- Every corner angle of an affinely independent embedded `2`-cell is strictly less than `π`. -/
public theorem triangleCornerAngle_lt_pi (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) :
    triangleCornerAngle K emb hInd t j < Real.pi := by
  rw [triangleCornerAngle_apply]
  have hne1 : j + 1 ≠ j := by fin_cases j <;> decide
  have hne2 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have hne3 : j ≠ j + 2 := by fin_cases j <;> decide
  exact EuclideanGeometry.angle_lt_pi_of_not_collinear
    (not_collinear_triangle_corners (hInd t) hne1 hne2 hne3)

/-- Sum of the three corner angles of any embedded `2`-cell equals `π`. -/
public theorem sum_triangleCornerAngle_eq_pi (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) :
    ∑ j : Fin 3, triangleCornerAngle K emb hInd t j = Real.pi := by
  rw [Fin.sum_univ_three]
  simp only [triangleCornerAngle_apply, Fin.isValue, show (0 : Fin 3) + 1 = 1 by decide,
    show (0 : Fin 3) + 2 = 2 by decide, show (1 : Fin 3) + 1 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide]
  have hp := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (emb (t.vertexEmbedding 2)) ((hInd t).injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hc0 : ∠ (emb (t.vertexEmbedding 1)) (emb (t.vertexEmbedding 0))
      (emb (t.vertexEmbedding 2)) =
      ∠ (emb (t.vertexEmbedding 2)) (emb (t.vertexEmbedding 0))
        (emb (t.vertexEmbedding 1)) :=
    EuclideanGeometry.angle_comm _ _ _
  have hc1 : ∠ (emb (t.vertexEmbedding 2)) (emb (t.vertexEmbedding 1))
      (emb (t.vertexEmbedding 0)) =
      ∠ (emb (t.vertexEmbedding 0)) (emb (t.vertexEmbedding 1))
        (emb (t.vertexEmbedding 2)) :=
    EuclideanGeometry.angle_comm _ _ _
  have hc2 : ∠ (emb (t.vertexEmbedding 0)) (emb (t.vertexEmbedding 2))
      (emb (t.vertexEmbedding 1)) =
      ∠ (emb (t.vertexEmbedding 1)) (emb (t.vertexEmbedding 2))
        (emb (t.vertexEmbedding 0)) :=
    EuclideanGeometry.angle_comm _ _ _
  linarith

variable [Fintype ι]

/-- Total cone angle `θ_v` around vertex `v` in an affinely independent embedded triangulation
`(K, emb)`. -/
public noncomputable def vertexConeAngleSum (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) : ℝ :=
  abstractVertexConeAngleSum K (triangleCornerAngle K emb hInd) v

/-- Pointwise evaluation of `vertexConeAngleSum`. -/
public theorem vertexConeAngleSum_apply (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) :
    vertexConeAngleSum K emb hInd v =
      ∑ t : K.RealizationCell 2,
        ∑ j : Fin 3, if t.vertexEmbedding j = v then triangleCornerAngle K emb hInd t j else 0 :=
  abstractVertexConeAngleSum_apply K (triangleCornerAngle K emb hInd) v

/-- Total cone angle summed over all vertices equals `F π`. -/
public theorem sum_vertexConeAngleSum_eq_faceCount_mul_pi (K : AbstractSimplicialComplex ι)
    (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) :
    ∑ v : ι, vertexConeAngleSum K emb hInd v = (K.faceCount 2 : ℝ) * Real.pi :=
  sum_abstractVertexConeAngleSum_eq_faceCount_mul_pi K (triangleCornerAngle K emb hInd)
    (sum_triangleCornerAngle_eq_pi K emb hInd)

/-- Discrete Gaussian angle defect `K_v = 2π - θ_v` at vertex `v`. -/
public noncomputable def interiorAngleDefect (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) : ℝ :=
  abstractInteriorAngleDefect K (triangleCornerAngle K emb hInd) v

/-- Pointwise evaluation of `interiorAngleDefect`. -/
@[grind =]
public theorem interiorAngleDefect_apply (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) :
    interiorAngleDefect K emb hInd v = 2 * Real.pi - vertexConeAngleSum K emb hInd v := by
  rfl

/-- Boundary geodesic curvature `κ_v = π - θ_v` at vertex `v`. -/
public noncomputable def boundaryGeodesicCurvature (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) : ℝ :=
  abstractBoundaryGeodesicCurvature K (triangleCornerAngle K emb hInd) v

/-- Pointwise evaluation of `boundaryGeodesicCurvature`. -/
@[grind =]
public theorem boundaryGeodesicCurvature_apply (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) :
    boundaryGeodesicCurvature K emb hInd v = Real.pi - vertexConeAngleSum K emb hInd v := by
  rfl

/-- Total discrete vertex curvature `∑_{v ∈ K⁰ \ ∂K} K_v + ∑_{v ∈ K⁰ ∩ ∂K} κ_v` on `(K, emb)`. -/
public noncomputable def totalVertexCurvature (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) : ℝ :=
  abstractAngleDefectTotal K (triangleCornerAngle K emb hInd)

/-- Decomposition of `totalVertexCurvature` into the sum of interior angle defects over
non-boundary vertices plus the sum of boundary geodesic curvatures over boundary ridge vertices,
valid for any decidability instance on `isBoundaryRidgeVertex K`. -/
public theorem totalVertexCurvature_eq_sum_add_sum (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    [DecidablePred (fun v : ι ↦ isBoundaryRidgeVertex K v)] :
    totalVertexCurvature K emb hInd =
      (∑ v : ι with ¬ isBoundaryRidgeVertex K v, interiorAngleDefect K emb hInd v) +
        ∑ v : ι with isBoundaryRidgeVertex K v, boundaryGeodesicCurvature K emb hInd v :=
  abstractAngleDefectTotal_eq_sum_add_sum K (triangleCornerAngle K emb hInd)

end EuclideanCornerAngles

/-! ### 2. Pseudomanifold compatibility and Descartes–Gauss–Bonnet theorems -/

section PseudomanifoldAndGaussBonnet

variable {ι : Type*}

/-- In every finite weak `2`-pseudomanifold, every `1`-cell is incident to either `1` or `2`
triangles. -/
public theorem incidentTriangleCount_le_two_of_isWeakPseudomanifold [Finite ι]
    (K : AbstractSimplicialComplex ι) (hweak : K.IsWeakPseudomanifold 2) :
    ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2 := by
  intro e
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge 2 e.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨e.1.2, e.2⟩
  have hweak' := AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweak
  rcases hweak'.isBoundaryRidge_or_isInteriorRidge hridge with hb | hi
  · exact Or.inl ((isBoundaryRidge_two_iff_incidentTriangleCount_eq_one K e).mp
      (AbstractSimplicialComplex.isBoundaryRidge_iff.mpr hb))
  · exact Or.inr ((isInteriorRidge_two_iff_incidentTriangleCount_eq_two K e).mp
      (AbstractSimplicialComplex.isInteriorRidge_iff.mpr hi))

/-- A closed weak `2`-pseudomanifold has no boundary ridge vertices. -/
public theorem no_boundaryVertex_of_isClosedWeakPseudomanifold
    (K : AbstractSimplicialComplex ι) (hclosed : K.IsClosedWeakPseudomanifold 2) :
    ∀ v : ι, ¬ isBoundaryRidgeVertex K v := by
  intro v hv
  obtain ⟨e, he, _⟩ := (isBoundaryRidgeVertex_iff_exists_isBoundaryRidge K v).mp hv
  have hbot : K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary 2 = ⊥ := by
    rw [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    exact (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).2
  exact PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot e.1.1
    (AbstractSimplicialComplex.isBoundaryRidge_iff.mp he)

/-- A closed weak `2`-pseudomanifold has zero boundary vertices. -/
public theorem boundaryVertexCount_eq_zero_of_isClosedWeakPseudomanifold
    (K : AbstractSimplicialComplex ι) (hclosed : K.IsClosedWeakPseudomanifold 2) :
    boundaryVertexCount K = 0 := by
  rw [boundaryVertexCount_def]
  have hempty : {v : ι | isBoundaryRidgeVertex K v} = ∅ :=
    Set.eq_empty_of_forall_notMem (no_boundaryVertex_of_isClosedWeakPseudomanifold K hclosed)
  rw [hempty, Set.ncard_empty]

/-- A closed weak `2`-pseudomanifold has zero boundary edges. -/
public theorem boundaryEdgeCount_eq_zero_of_isClosedWeakPseudomanifold
    (K : AbstractSimplicialComplex ι) (hclosed : K.IsClosedWeakPseudomanifold 2) :
    boundaryEdgeCount K = 0 := by
  rw [boundaryEdgeCount_def]
  have hbot : K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary 2 = ⊥ := by
    rw [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    exact (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).2
  have hno := PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot
  have hempty : {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦
      hno e.1.1 (AbstractSimplicialComplex.isBoundaryRidge_iff.mp he)
  rw [hempty, Set.ncard_empty]

section LinearOrderTheorems

variable [Fintype ι] [LinearOrder ι]

/-- On a closed weak `2`-pseudomanifold, `abstractAngleDefectTotal K α` simplifies to the sum
of interior angle defects over all vertices. -/
public theorem abstractAngleDefectTotal_eq_sum_of_isClosedWeakPseudomanifold
    (K : AbstractSimplicialComplex ι) (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hclosed : K.IsClosedWeakPseudomanifold 2) :
    abstractAngleDefectTotal K α = ∑ v : ι, abstractInteriorAngleDefect K α v := by
  classical
  rw [abstractAngleDefectTotal_eq_sum_add_sum]
  have hnb := no_boundaryVertex_of_isClosedWeakPseudomanifold K hclosed
  have hfilt1 : (Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnb v, not_false_eq_true]
  have hfilt2 : (Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnb v, Finset.notMem_empty]
  rw [hfilt1, hfilt2, Finset.sum_empty, add_zero]

/-- Unconditional intrinsic discrete Gauss–Bonnet defect identity: whenever every edge has `1` or
`2` incident triangles and every cell's `α`-angles sum to `π`,
`abstractAngleDefectTotal K α = 2π χ(K) + π (E_bd - V_bd)`. -/
public theorem abstractAngleDefectTotal_unconditional_defect
    (K : AbstractSimplicialComplex ι) (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hsum : ∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi)
    (h12 : ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) :
    abstractAngleDefectTotal K α =
      2 * Real.pi * (simplicialEulerChar K 2 : ℝ) +
        Real.pi * ((boundaryEdgeCount K : ℝ) - (boundaryVertexCount K : ℝ)) := by
  rw [abstractAngleDefectTotal_eq_eulerCombo_mul_pi K α hsum]
  have hc : (2 * (interiorVertexCount K : ℝ) + (boundaryVertexCount K : ℝ) -
      (K.faceCount 2 : ℝ)) =
      2 * (simplicialEulerChar K 2 : ℝ) +
        ((boundaryEdgeCount K : ℝ) - (boundaryVertexCount K : ℝ)) := by
    exact_mod_cast combinatorial_surface_euler_doubleCount K h12
  rw [hc]
  ring

/-- Exact intrinsic Descartes–Gauss–Bonnet identity on a bounded `2`-surface:
`abstractAngleDefectTotal K α = 2π χ(K)`. -/
public theorem abstractAngleDefectTotal_eq_twoPiChi
    (K : AbstractSimplicialComplex ι) (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hsum : ∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi)
    (h12 : ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2)
    (hdeg : ∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) :
    abstractAngleDefectTotal K α = 2 * Real.pi * (simplicialEulerChar K 2 : ℝ) := by
  rw [abstractAngleDefectTotal_eq_eulerCombo_mul_pi K α hsum]
  have hc : (2 * (interiorVertexCount K : ℝ) + (boundaryVertexCount K : ℝ) -
      (K.faceCount 2 : ℝ)) = 2 * (simplicialEulerChar K 2 : ℝ) := by
    exact_mod_cast combinatorial_surface_euler_eq_two_mul_eulerChar K h12 hdeg
  rw [hc]
  ring

/-- Exact intrinsic Descartes–Gauss–Bonnet identity on a closed weak `2`-pseudomanifold:
`∑_v (2π - θ_v) = 2π χ(K)`. -/
public theorem abstractInteriorAngleDefect_closed_eq_twoPiChi
    (K : AbstractSimplicialComplex ι) (α : K.RealizationCell 2 → Fin 3 → ℝ)
    (hsum : ∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi)
    (hclosed : K.IsClosedWeakPseudomanifold 2) :
    ∑ v : ι, abstractInteriorAngleDefect K α v =
      2 * Real.pi * (simplicialEulerChar K 2 : ℝ) := by
  rw [← abstractAngleDefectTotal_eq_sum_of_isClosedWeakPseudomanifold K α hclosed]
  exact abstractAngleDefectTotal_eq_twoPiChi K α hsum
    (incidentTriangleCount_le_two_of_isWeakPseudomanifold K
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).1)
    fun v hv ↦ absurd hv (no_boundaryVertex_of_isClosedWeakPseudomanifold K hclosed v)

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- On a closed weak `2`-pseudomanifold, `totalVertexCurvature K emb hInd` equals the sum of
interior angle defects over all vertices. -/
public theorem totalVertexCurvature_eq_sum_of_isClosedWeakPseudomanifold
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hclosed : K.IsClosedWeakPseudomanifold 2) :
    totalVertexCurvature K emb hInd = ∑ v : ι, interiorAngleDefect K emb hInd v :=
  abstractAngleDefectTotal_eq_sum_of_isClosedWeakPseudomanifold K
    (triangleCornerAngle K emb hInd) hclosed

/-- Unconditional Euclidean Descartes–Gauss–Bonnet defect identity: whenever every edge has `1` or
`2` incident triangles, `totalVertexCurvature K emb hInd = 2π χ(K) + π (E_bd - V_bd)`. -/
public theorem descartesGaussBonnet_unconditional_defect
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (h12 : ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) :
    totalVertexCurvature K emb hInd =
      2 * Real.pi * (simplicialEulerChar K 2 : ℝ) +
        Real.pi * ((boundaryEdgeCount K : ℝ) - (boundaryVertexCount K : ℝ)) :=
  abstractAngleDefectTotal_unconditional_defect K (triangleCornerAngle K emb hInd)
    (sum_triangleCornerAngle_eq_pi K emb hInd) h12

/-- **Polyhedral Descartes–Gauss–Bonnet Theorem**:
1. For any affinely independent Euclidean triangulation `(K, emb)` whose edges have `1` or `2`
   incident triangles and whose boundary vertices have boundary degree `2`,
   `totalVertexCurvature K emb hInd = 2π χ(K)`.
2. The same exact identity holds whenever `K` is a weak `2`-pseudomanifold with boundary degree `2`.
3. For a closed weak `2`-pseudomanifold, `∑_v interiorAngleDefect K emb hInd v = 2π χ(K)`.
4. For any intrinsic per-triangle angle assignment `α` with `∑ j, α t j = π`, both the
   bounded-surface (each `1`-cell incident to `1` or `2` triangles, or `IsWeakPseudomanifold 2`,
   with `deg_bd = 2`) and closed-surface Descartes–Gauss–Bonnet identities hold. -/
public theorem descartesGaussBonnet_angleDefect_twoPiChi
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) :
    ((∀ e : K.RealizationCell 1,
        incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) →
      (∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) →
      totalVertexCurvature K emb hInd = 2 * Real.pi * (simplicialEulerChar K 2 : ℝ)) ∧
    (K.IsWeakPseudomanifold 2 →
      (∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) →
      totalVertexCurvature K emb hInd = 2 * Real.pi * (simplicialEulerChar K 2 : ℝ)) ∧
    (K.IsClosedWeakPseudomanifold 2 →
      ∑ v : ι, interiorAngleDefect K emb hInd v =
        2 * Real.pi * (simplicialEulerChar K 2 : ℝ)) ∧
    (∀ α : K.RealizationCell 2 → Fin 3 → ℝ,
      (∀ t : K.RealizationCell 2, ∑ j : Fin 3, α t j = Real.pi) →
      ((∀ e : K.RealizationCell 1,
          incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) →
        (∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) →
        abstractAngleDefectTotal K α = 2 * Real.pi * (simplicialEulerChar K 2 : ℝ)) ∧
      (K.IsWeakPseudomanifold 2 →
        (∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) →
        abstractAngleDefectTotal K α = 2 * Real.pi * (simplicialEulerChar K 2 : ℝ)) ∧
      (K.IsClosedWeakPseudomanifold 2 →
        ∑ v : ι, abstractInteriorAngleDefect K α v =
          2 * Real.pi * (simplicialEulerChar K 2 : ℝ))) := by
  refine ⟨fun h12 hdeg ↦ abstractAngleDefectTotal_eq_twoPiChi K _
      (sum_triangleCornerAngle_eq_pi K emb hInd) h12 hdeg,
    fun hweak hdeg ↦ abstractAngleDefectTotal_eq_twoPiChi K _
      (sum_triangleCornerAngle_eq_pi K emb hInd)
      (incidentTriangleCount_le_two_of_isWeakPseudomanifold K hweak) hdeg,
    fun hclosed ↦ abstractInteriorAngleDefect_closed_eq_twoPiChi K _
      (sum_triangleCornerAngle_eq_pi K emb hInd) hclosed,
    fun α hsum ↦ ⟨fun h12 hdeg ↦ abstractAngleDefectTotal_eq_twoPiChi K α hsum h12 hdeg,
      fun hweak hdeg ↦ abstractAngleDefectTotal_eq_twoPiChi K α hsum
        (incidentTriangleCount_le_two_of_isWeakPseudomanifold K hweak) hdeg,
      fun hclosed ↦ abstractInteriorAngleDefect_closed_eq_twoPiChi K α hsum hclosed⟩⟩

end LinearOrderTheorems
end PseudomanifoldAndGaussBonnet

end PaperLib.Geometry.DiscreteDifferential.WhitneyFormGaussBonnet
