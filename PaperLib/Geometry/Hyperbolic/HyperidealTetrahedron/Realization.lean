module

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.GramMatrix
public import PaperLib.Geometry.Hyperbolic.HyperplanePolarity
public import PaperLib.Geometry.Hyperbolic.Simplex.Volume
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hyperideal Tetrahedra: Beltrami–Klein Realization and Luo–Yang Characterization

This module constructs the Lorentzian geometric realization, dual hexagonal face normals,
compact convex Beltrami–Klein polyhedron, canonical Cholesky realization, Luo–Yang four-way
realizability characterization, and sharp boundary witnesses for compactly truncated hyperideal
tetrahedra in three-dimensional hyperbolic space under standard Lean axioms.

Given an admissible realization `u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)` of positive edge
lengths `ℓ : Fin 6 → ℝ`, the twelve corner points `hu.corner hab` lie on the upper unit
hyperboloid with edge distances `edgeLen ℓ a b`, vertex-triangle side lengths
`vertexEdgeLength ℓ i j k`, and vertex-triangle interior angles `dihedralAngle ℓ i h`. Their
eight-half-space Beltrami–Klein polyhedron `kleinPolyhedron u` is compact, convex, contained in
the open unit ball `Metric.ball 0 1`, and has finite strictly positive hyperbolic volume
`polyhedronVolume u`. Conversely, for every `ℓ ∈ lengthSpace`, the explicit Cholesky tuple
`choleskyNormals ℓ` produces an admissible realization, completing the Luo–Yang equivalence
`luo_yang_tfae`.

## Main declarations

* **Geometric realizations and dual hexagonal normals**: `cornerVec`, `IsAdmissibleRealization`,
  `IsAdmissibleRealization.pos`, `IsAdmissibleRealization.linearIndependent`,
  `IsAdmissibleRealization.lorentzForm_eq`, `IsAdmissibleRealization.normalGramMatrix_eq`,
  `IsAdmissibleRealization.isSpacelikeUnit`, `IsAdmissibleRealization.mem_lengthSpace`,
  `IsAdmissibleRealization.perm`, `IsAdmissibleRealization.corner`,
  `lorentzForm_cornerVec_self_normal`, `lorentzForm_cornerVec_normal_neg`,
  `corner_mem_hyperboloidGeodesic_normal`, `corner_mem_hyperboloidHalfSpace_normal`, `hexNormal`,
  `isSpacelikeUnit_hexNormal`, `lorentzForm_hexNormal_normal_of_ne`,
  `lorentzForm_hexNormal_hexNormal`, `corner_mem_hyperboloidGeodesic_hexNormal`,
  `corner_mem_hyperboloidHalfSpace_hexNormal`, `hyperboloidDist_corner_swap`,
  `hyperboloidDist_corner_vertex`, `isNoncollinearTriple_corner_vertex`,
  `hyperboloidAngle_corner_vertex`.
* **Beltrami–Klein polyhedron and volume**: `kleinPolyhedron`, `polyhedronVolume`,
  `convex_kleinPolyhedron`, `isClosed_kleinPolyhedron`,
  `kleinCoord_corner_mem_kleinPolyhedron`, `kleinPolyhedron_subset_ball`,
  `isCompact_kleinPolyhedron`, `measurableSet_kleinPolyhedron`,
  `kleinVolumeMeasure_kleinPolyhedron_lt_top`, `polyhedronVolume_pos`.
* **Cholesky realization, angle-sum bound, and Luo–Yang characterization**: `choleskyNormals`,
  `volume`, `isAdmissibleRealization_choleskyNormals`, `volume_pos`, `dihedralAngle_sum_lt_pi`,
  `IsStrictVertexTriangle`, `exists_isAdmissibleRealization_iff_mem_lengthSpace`,
  `mem_lengthSpace_iff_forall_vertex_triangle`, `mem_lengthSpace_iff_exists_vertex_triangle`,
  `luo_yang_tfae`.
* **Regular and boundary sharpness witnesses**: `regularLengths`, `gramNegDet_regularLengths`,
  `regularLengths_mem_lengthSpace`, `dihedralMap_regularLengths`, `oneEdgeFamily`,
  `oneEdgeFamily_pos`, `gramNegDet_oneEdgeFamily`, `gramNegDet_oneEdgeFamily_seventeen`,
  `gramNegDet_oneEdgeFamily_eighteen`, `not_exists_isAdmissibleRealization_oneEdgeFamily_eighteen`.

## References

* X. Bao and F. Bonahon, *Hyperideal polyhedra in hyperbolic 3-space*, Bull. Soc. Math. France
  130 (2002), 457–491.
* R. Frigerio and C. Petronio, *Construction and recognition of hyperbolic 3-manifolds with
  geodesic boundary*, Trans. Amer. Math. Soc. 356 (2004), 3243–3282.
* F. Luo and T. Yang, *Volume and rigidity of hyperbolic polyhedral 3-manifolds*, J. Topol. 11
  (2018), 1–29.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Springer, 2006.
-/

public section

open Matrix Set MeasureTheory
open scoped InnerProductSpace

namespace HyperidealTetrahedron

/-! ### 1. Geometric realizations, dual hexagonal normals, and Beltrami–Klein polyhedron -/

/-- Ambient corner vector `((cosh ℓ_{ab}) • u a + u b) / sinh ℓ_{ab}` of the truncated edge
`{a, b}` on the vertex-truncating hyperplane of `u a`. -/
noncomputable def cornerVec (ℓ : Fin 6 → ℝ) (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
    (a b : Fin 4) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (Real.sinh (edgeLen ℓ a b))⁻¹ • (Real.cosh (edgeLen ℓ a b) • u a + u b)

theorem cornerVec_def (ℓ : Fin 6 → ℝ) (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    cornerVec ℓ u a b =
      (Real.sinh (edgeLen ℓ a b))⁻¹ • (Real.cosh (edgeLen ℓ a b) • u a + u b) := by rfl

@[simp, grind =]
theorem cornerVec_self (ℓ : Fin 6 → ℝ) (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    cornerVec ℓ u a a = 0 := by simp [cornerVec_def]

@[simp]
theorem cornerVec_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ)
    (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    cornerVec (permLengths σ ℓ) (u ∘ σ) a b = cornerVec ℓ u (σ a) (σ b) := by
  simp [cornerVec_def]

/-- Four vectors `u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)` form an **admissible realization** of
edge lengths `ℓ` if all six edge lengths are positive, `u` is linearly independent with Lorentzian
Gram matrix `gramMatrix ℓ`, and all twelve corner vectors lie on the future unit hyperboloid. -/
def IsAdmissibleRealization (ℓ : Fin 6 → ℝ) (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ e, 0 < ℓ e) ∧ LinearIndependent ℝ u ∧
    (∀ a b, TauCeti.lorentzForm (u a) (u b) = gramMatrix ℓ a b) ∧
    (∀ a b, a ≠ b → cornerVec ℓ u a b ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)))

theorem isAdmissibleRealization_def (ℓ : Fin 6 → ℝ)
    (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsAdmissibleRealization ℓ u =
      ((∀ e, 0 < ℓ e) ∧ LinearIndependent ℝ u ∧
        (∀ a b, TauCeti.lorentzForm (u a) (u b) = gramMatrix ℓ a b) ∧
        (∀ a b, a ≠ b → cornerVec ℓ u a b ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)))) :=
  by rfl

@[simp, grind =]
theorem isAdmissibleRealization_iff {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} :
    IsAdmissibleRealization ℓ u ↔
      (∀ e, 0 < ℓ e) ∧ LinearIndependent ℝ u ∧
        (∀ a b, TauCeti.lorentzForm (u a) (u b) = gramMatrix ℓ a b) ∧
        (∀ a b, a ≠ b → cornerVec ℓ u a b ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))) :=
  Iff.rfl

theorem IsAdmissibleRealization.pos {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) : ∀ e, 0 < ℓ e := (isAdmissibleRealization_iff.mp hu).1

theorem IsAdmissibleRealization.linearIndependent {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    LinearIndependent ℝ u := (isAdmissibleRealization_iff.mp hu).2.1

theorem IsAdmissibleRealization.lorentzForm_eq {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a b : Fin 4) :
    TauCeti.lorentzForm (u a) (u b) = gramMatrix ℓ a b :=
  (isAdmissibleRealization_iff.mp hu).2.2.1 a b

theorem IsAdmissibleRealization.normalGramMatrix_eq {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    TauCeti.Hyperboloid.normalGramMatrix u = gramMatrix ℓ := by
  ext a b; rw [TauCeti.Hyperboloid.normalGramMatrix_apply, hu.lorentzForm_eq a b]

theorem IsAdmissibleRealization.isSpacelikeUnit {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a : Fin 4) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (u a) := by
  rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff, hu.lorentzForm_eq, gramMatrix_apply_same]

theorem IsAdmissibleRealization.mem_lengthSpace {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    ℓ ∈ lengthSpace := by
  rw [HyperidealTetrahedron.mem_lengthSpace]
  refine ⟨hu.pos, ?_⟩
  have hdet := TauCeti.Hyperboloid.det_normalGramMatrix_neg hu.linearIndependent
  rw [hu.normalGramMatrix_eq, gramNegDet_def] at *; linarith

/-- `IsAdmissibleRealization` is equivariant under `S₄` vertex permutations. -/
theorem IsAdmissibleRealization.perm {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (σ : Equiv.Perm (Fin 4))
    (hu : IsAdmissibleRealization ℓ u) :
    IsAdmissibleRealization (permLengths σ ℓ) (u ∘ σ) := by
  rw [isAdmissibleRealization_iff]
  refine ⟨permLengths_pos σ hu.pos, hu.linearIndependent.comp σ σ.injective, ?_, ?_⟩
  · intro a b
    rw [Function.comp_apply, Function.comp_apply, hu.lorentzForm_eq, gramMatrix_permLengths,
      submatrix_apply]
  · intro a b hab
    rw [cornerVec_permLengths]
    exact (isAdmissibleRealization_iff.mp hu).2.2.2 (σ a) (σ b) (σ.injective.ne hab)

/-- Corner point on `TauCeti.hyperboloid` associated to `a ≠ b` in an admissible realization. -/
noncomputable def IsAdmissibleRealization.corner {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  ⟨cornerVec ℓ u a b, (isAdmissibleRealization_iff.mp hu).2.2.2 a b hab⟩

@[simp, grind =]
theorem IsAdmissibleRealization.coe_corner {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    (hu.corner hab : ℝ × EuclideanSpace ℝ (Fin 3)) = cornerVec ℓ u a b := by rfl

private lemma lorentzForm_cornerVec_left {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (a b : Fin 4)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.lorentzForm (cornerVec ℓ u a b) w =
      (Real.sinh (edgeLen ℓ a b))⁻¹ *
        (Real.cosh (edgeLen ℓ a b) * TauCeti.lorentzForm (u a) w +
          TauCeti.lorentzForm (u b) w) := by
  simp only [cornerVec_def, map_smul, map_add, smul_apply, add_apply, smul_eq_mul]

/-- `cornerVec ℓ u a b` is Lorentz-orthogonal to `u a`. -/
theorem lorentzForm_cornerVec_self_normal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    TauCeti.lorentzForm (cornerVec ℓ u a b) (u a) = 0 := by
  rw [lorentzForm_cornerVec_left, hu.lorentzForm_eq, hu.lorentzForm_eq,
    gramMatrix_apply_same, gramMatrix_apply_of_ne ℓ hab.symm, edgeLen_comm ℓ b a]
  ring

/-- For `c ≠ a`, `lorentzForm (cornerVec ℓ u a b) (u c) < 0`. -/
theorem lorentzForm_cornerVec_normal_neg {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) :
    TauCeti.lorentzForm (cornerVec ℓ u a b) (u c) < 0 := by
  have hsab : 0 < Real.sinh (edgeLen ℓ a b) := Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hab)
  rw [lorentzForm_cornerVec_left, hu.lorentzForm_eq, hu.lorentzForm_eq,
    gramMatrix_apply_of_ne ℓ hac]
  by_cases hbc : b = c
  · subst hbc
    rw [gramMatrix_apply_same]
    have hcs := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ a b)
    have hval : (Real.sinh (edgeLen ℓ a b))⁻¹ *
        (Real.cosh (edgeLen ℓ a b) * -Real.cosh (edgeLen ℓ a b) + 1) =
        -Real.sinh (edgeLen ℓ a b) := by
      field_simp [hsab.ne']; linear_combination -hcs
    rw [hval]; linarith
  · rw [gramMatrix_apply_of_ne ℓ hbc]
    have hneg : Real.cosh (edgeLen ℓ a b) * -Real.cosh (edgeLen ℓ a c) +
        -Real.cosh (edgeLen ℓ b c) < 0 := by
      nlinarith [Real.one_le_cosh (edgeLen ℓ a b), Real.one_le_cosh (edgeLen ℓ a c),
        Real.one_le_cosh (edgeLen ℓ b c)]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hsab) hneg

/-- `hu.corner hab` lies on `hyperboloidGeodesic (u a)`. -/
theorem corner_mem_hyperboloidGeodesic_normal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    hu.corner hab ∈ TauCeti.Hyperboloid.hyperboloidGeodesic (u a) := by
  rw [TauCeti.Hyperboloid.mem_hyperboloidGeodesic, hu.coe_corner]
  exact lorentzForm_cornerVec_self_normal hu hab

/-- `hu.corner hab` lies in every `hyperboloidHalfSpace (u c)`. -/
theorem corner_mem_hyperboloidHalfSpace_normal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) :
    hu.corner hab ∈ TauCeti.Hyperboloid.hyperboloidHalfSpace (u c) := by
  rw [TauCeti.Hyperboloid.mem_hyperboloidHalfSpace, hu.coe_corner]
  by_cases hac : a = c
  · subst hac; exact (lorentzForm_cornerVec_self_normal hu hab).le
  · exact (lorentzForm_cornerVec_normal_neg hu hab hac).le

/-- Unit spacelike normal `hexNormal u a` of the `a`-th hexagonal face, obtained by normalizing
`TauCeti.Hyperboloid.dualFaceVec u a`. -/
noncomputable def hexNormal (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
    (TauCeti.Hyperboloid.dualFaceVec u a)))⁻¹ • TauCeti.Hyperboloid.dualFaceVec u a

theorem hexNormal_def (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    hexNormal u a =
      (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
        (TauCeti.Hyperboloid.dualFaceVec u a)))⁻¹ • TauCeti.Hyperboloid.dualFaceVec u a := by rfl

private lemma lorentzForm_dualFaceVec_self_pos {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a : Fin 4) :
    0 < TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
      (TauCeti.Hyperboloid.dualFaceVec u a) := by
  rw [TauCeti.Hyperboloid.lorentzForm_dualFaceVec_self_pos_iff hu.linearIndependent a,
    hu.normalGramMatrix_eq]
  exact cofactor_gramMatrix_diag_neg ℓ a

/-- Every `hexNormal u a` is a unit spacelike normal when `IsAdmissibleRealization ℓ u`. -/
theorem isSpacelikeUnit_hexNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a : Fin 4) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (hexNormal u a) := by
  have hpos := lorentzForm_dualFaceVec_self_pos hu a
  simp only [TauCeti.Hyperboloid.isSpacelikeUnit_iff, hexNormal_def, map_smul,
    smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]

/-- `hexNormal u a` is Lorentz-orthogonal to `u b` for `a ≠ b`. -/
theorem lorentzForm_hexNormal_normal_of_ne {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    TauCeti.lorentzForm (hexNormal u a) (u b) = 0 := by
  rw [hexNormal_def, map_smul, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent a b,
    ite_eq_right_iff.mpr fun h ↦ absurd h hab, mul_zero]

/-- Lorentzian inner product of `hexNormal u a` and `hexNormal u b` equals
`-cos (dihedralAngle ℓ c d)` along the shared edge `{c, d}`. -/
theorem lorentzForm_hexNormal_hexNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) :
    TauCeti.lorentzForm (hexNormal u a) (hexNormal u b) = -Real.cos (dihedralAngle ℓ c d) := by
  have hca : (TauCeti.Hyperboloid.normalGramMatrix u).cofactor a a < 0 := by
    rw [hu.normalGramMatrix_eq]; exact cofactor_gramMatrix_diag_neg ℓ a
  have hcb : (TauCeti.Hyperboloid.normalGramMatrix u).cofactor b b < 0 := by
    rw [hu.normalGramMatrix_eq]; exact cofactor_gramMatrix_diag_neg ℓ b
  have hex_eq (i : Fin 4) :
      hexNormal u i =
        (Real.sqrt (-(TauCeti.Hyperboloid.normalGramMatrix u).cofactor i i /
          -(TauCeti.Hyperboloid.normalGramMatrix u).det))⁻¹ •
          TauCeti.Hyperboloid.dualFaceVec u i := by
    rw [hexNormal_def, TauCeti.Hyperboloid.lorentzForm_dualFaceVec_dualFaceVec
      hu.linearIndependent i i, neg_div_neg_eq]
  rw [TauCeti.Hyperboloid.lorentzForm_ultraIdealDual hu.linearIndependent hca hcb (hex_eq a)
      (hex_eq b), hu.normalGramMatrix_eq,
    cos_dihedralAngle hu.mem_lengthSpace hab hac had hbc hbd hcd, neg_div]

/-- Each corner `hu.corner hab` lies on `hyperboloidGeodesic (hexNormal u c)` for `c ≠ a, b`. -/
theorem corner_mem_hyperboloidGeodesic_hexNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hu.corner hab ∈ TauCeti.Hyperboloid.hyperboloidGeodesic (hexNormal u c) := by
  rw [TauCeti.Hyperboloid.mem_hyperboloidGeodesic, hu.coe_corner, lorentzForm_cornerVec_left,
    TauCeti.lorentzForm_comm (u a), TauCeti.lorentzForm_comm (u b),
    lorentzForm_hexNormal_normal_of_ne hu hac.symm,
    lorentzForm_hexNormal_normal_of_ne hu hbc.symm]
  ring

/-- Each corner `hu.corner hab` lies in `hyperboloidHalfSpace (hexNormal u c)` for every `c`. -/
theorem corner_mem_hyperboloidHalfSpace_hexNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) :
    hu.corner hab ∈ TauCeti.Hyperboloid.hyperboloidHalfSpace (hexNormal u c) := by
  simp only [TauCeti.Hyperboloid.mem_hyperboloidHalfSpace, hu.coe_corner,
    lorentzForm_cornerVec_left, hexNormal_def, TauCeti.lorentzForm_comm (u a),
    TauCeti.lorentzForm_comm (u b), map_smul, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
  have hsab : 0 < Real.sinh (edgeLen ℓ a b) := Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hab)
  have hscale : 0 ≤ (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u c)
      (TauCeti.Hyperboloid.dualFaceVec u c)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hca : Real.cosh (edgeLen ℓ a b) * (if c = a then (-1 : ℝ) else 0) ≤ 0 := by
    split_ifs <;> linarith [Real.one_le_cosh (edgeLen ℓ a b)]
  have hcb : (if c = b then (-1 : ℝ) else 0) ≤ 0 := by split_ifs <;> norm_num
  exact mul_nonpos_of_nonneg_of_nonpos hscale
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsab.le) (by linarith))

/-- Hyperbolic distance between opposite corners `hu.corner hab` and `hu.corner hab.symm` along
edge `{a, b}` equals `edgeLen ℓ a b`. -/
theorem hyperboloidDist_corner_swap {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    TauCeti.Hyperboloid.hyperboloidDist (hu.corner hab) (hu.corner hab.symm) = edgeLen ℓ a b := by
  have hel_pos : 0 < edgeLen ℓ a b := edgeLen_pos hu.pos hab
  have hsab : 0 < Real.sinh (edgeLen ℓ a b) := Real.sinh_pos_iff.mpr hel_pos
  have hcosh : Real.cosh (TauCeti.Hyperboloid.hyperboloidDist
      (hu.corner hab) (hu.corner hab.symm)) = Real.cosh (edgeLen ℓ a b) := by
    rw [TauCeti.Hyperboloid.cosh_hyperboloidDist, hu.coe_corner, hu.coe_corner,
      lorentzForm_cornerVec_left, TauCeti.lorentzForm_comm (u a), TauCeti.lorentzForm_comm (u b),
      lorentzForm_cornerVec_left, lorentzForm_cornerVec_left,
      hu.lorentzForm_eq, hu.lorentzForm_eq, hu.lorentzForm_eq, hu.lorentzForm_eq,
      gramMatrix_apply_same, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ hab, gramMatrix_apply_of_ne ℓ hab.symm, edgeLen_comm ℓ b a]
    have hcs := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ a b)
    field_simp [hsab.ne']; linear_combination hcs
  exact Real.cosh_strictMonoOn.injOn
    (TauCeti.Hyperboloid.hyperboloidDist_nonneg _ _) hel_pos.le hcosh

/-- Hyperbolic distance between corners `hu.corner hij` and `hu.corner hik` on the `i`-th
vertex-truncating plane equals `vertexEdgeLength ℓ i j k`. -/
theorem hyperboloidDist_corner_vertex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TauCeti.Hyperboloid.hyperboloidDist (hu.corner hij) (hu.corner hik) =
      vertexEdgeLength ℓ i j k := by
  have hv_pos : 0 < vertexEdgeLength ℓ i j k := vertexEdgeLength_pos hu.pos hij hik
  have hsij := (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hij)).ne'
  have hsik := (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hik)).ne'
  have hcosh : Real.cosh (TauCeti.Hyperboloid.hyperboloidDist (hu.corner hij) (hu.corner hik)) =
      Real.cosh (vertexEdgeLength ℓ i j k) := by
    rw [TauCeti.Hyperboloid.cosh_hyperboloidDist, cosh_vertexEdgeLength hu.pos hij hik,
      vertexEdgeCosh_def, hu.coe_corner, hu.coe_corner, lorentzForm_cornerVec_left,
      TauCeti.lorentzForm_comm (u i), lorentzForm_cornerVec_self_normal hu hik,
      TauCeti.lorentzForm_comm (u j), lorentzForm_cornerVec_left,
      hu.lorentzForm_eq, hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ hij,
      gramMatrix_apply_of_ne ℓ hjk.symm, edgeLen_comm ℓ k j]
    field_simp [hsij, hsik]; ring
  exact Real.cosh_strictMonoOn.injOn
    (TauCeti.Hyperboloid.hyperboloidDist_nonneg _ _) hv_pos.le hcosh

/-- The three corners on vertex-truncating plane `i` form a noncollinear hyperbolic triangle. -/
theorem isNoncollinearTriple_corner_vertex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {i j k h : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h)
    (hkh : k ≠ h) :
    TauCeti.Hyperboloid.IsNoncollinearTriple (hu.corner hij) (hu.corner hik) (hu.corner hih) := by
  rw [TauCeti.Hyperboloid.isNoncollinearTriple_iff,
    hyperboloidDist_corner_vertex hu hij hik hjk,
    hyperboloidDist_corner_vertex hu hij hih hjh,
    hyperboloidDist_corner_vertex hu hik hih hkh]
  have hrad_pos : 0 < triangleRadical (vertexEdgeLength ℓ i j k) (vertexEdgeLength ℓ i j h)
      (vertexEdgeLength ℓ i k h) := by
    rw [triangleRadical_vertexEdgeLength hu.pos hij hik hih hjk hjh hkh]
    exact div_pos (mem_lengthSpace.mp hu.mem_lengthSpace).2 (mul_pos
      (mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hij)))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hik))))
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hih))))
  have htri := (triangleRadical_pos_iff (vertexEdgeLength_pos hu.pos hij hik)
    (vertexEdgeLength_pos hu.pos hij hih) (vertexEdgeLength_pos hu.pos hik hih)).mp hrad_pos
  exact ⟨htri.2.2, htri.2.1, by linarith [htri.1]⟩

/-- The interior angle of the `i`-th vertex triangle at corner `hu.corner hih` equals
`dihedralAngle ℓ i h`. -/
theorem hyperboloidAngle_corner_vertex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {i j k h : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h)
    (hkh : k ≠ h) :
    TauCeti.Hyperboloid.hyperboloidAngle (hu.corner hih) (hu.corner hij) (hu.corner hik) =
      dihedralAngle ℓ i h := by
  have hmem := dihedralAngle_mem_Ioo hu.mem_lengthSpace hih
  rw [TauCeti.Hyperboloid.hyperboloidAngle_def, TauCeti.Hyperboloid.hyperboloidCosAngle_eq_cosh,
    hyperboloidDist_corner_vertex hu hih hij hjh.symm,
    hyperboloidDist_corner_vertex hu hih hik hkh.symm,
    hyperboloidDist_corner_vertex hu hij hik hjk,
    vertexEdgeLength_comm ℓ i h j, vertexEdgeLength_comm ℓ i h k,
    ← cos_dihedralAngle_eq_vertex_cosine_law hu.mem_lengthSpace hij hik hih hjk hjh hkh,
    Real.arccos_cos hmem.1.le hmem.2.le]

/-- Truncated Beltrami–Klein polyhedron defined as the intersection of the four vertex-truncating
closed half-spaces and the four hexagonal closed half-spaces. -/
noncomputable def kleinPolyhedron (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋂ a : Fin 4, TauCeti.Hyperboloid.kleinHalfSpace (u a)) ∩
    (⋂ a : Fin 4, TauCeti.Hyperboloid.kleinHalfSpace (hexNormal u a))

theorem kleinPolyhedron_def (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    kleinPolyhedron u =
      (⋂ a : Fin 4, TauCeti.Hyperboloid.kleinHalfSpace (u a)) ∩
        (⋂ a : Fin 4, TauCeti.Hyperboloid.kleinHalfSpace (hexNormal u a)) := by rfl

@[simp, grind =]
theorem mem_kleinPolyhedron {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ kleinPolyhedron u ↔
      (∀ a : Fin 4, x ∈ TauCeti.Hyperboloid.kleinHalfSpace (u a)) ∧
        (∀ a : Fin 4, x ∈ TauCeti.Hyperboloid.kleinHalfSpace (hexNormal u a)) := by
  simp [kleinPolyhedron_def]

/-- Hyperbolic volume of `kleinPolyhedron u` with respect to `kleinVolumeMeasure 3`. -/
noncomputable def polyhedronVolume (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (TauCeti.Hyperboloid.kleinVolumeMeasure 3).real (kleinPolyhedron u)

theorem polyhedronVolume_def (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    polyhedronVolume u = (TauCeti.Hyperboloid.kleinVolumeMeasure 3).real (kleinPolyhedron u) :=
  by rfl

private lemma convex_kleinHalfSpace (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ (TauCeti.Hyperboloid.kleinHalfSpace w) := by
  intro x hx y hy s t hs ht hst
  rw [TauCeti.Hyperboloid.mem_kleinHalfSpace] at hx hy ⊢
  have heq : ((1 : ℝ), s • x + t • y) = s • ((1 : ℝ), x) + t • ((1 : ℝ), y) := by
    ext <;> simp [hst]
  rw [heq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- `kleinPolyhedron u` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_kleinPolyhedron (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ (kleinPolyhedron u) :=
  (convex_iInter fun a ↦ convex_kleinHalfSpace (u a)).inter
    (convex_iInter fun a ↦ convex_kleinHalfSpace (hexNormal u a))

private lemma isClosed_kleinHalfSpace (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsClosed (TauCeti.Hyperboloid.kleinHalfSpace w) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.lorentzForm ((1 : ℝ), x) w) := by
    simp only [TauCeti.lorentzForm_apply]
    exact (continuous_id.inner continuous_const).sub continuous_const
  rw [TauCeti.Hyperboloid.kleinHalfSpace_def]
  exact isClosed_le hcont continuous_const

/-- `kleinPolyhedron u` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_kleinPolyhedron (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsClosed (kleinPolyhedron u) :=
  (isClosed_iInter fun a ↦ isClosed_kleinHalfSpace (u a)).inter
    (isClosed_iInter fun a ↦ isClosed_kleinHalfSpace (hexNormal u a))

/-- Every Beltrami–Klein corner `kleinCoord (hu.corner hab)` belongs to `kleinPolyhedron u`. -/
theorem kleinCoord_corner_mem_kleinPolyhedron {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    TauCeti.Hyperboloid.kleinCoord (hu.corner hab) ∈ kleinPolyhedron u := by
  rw [TauCeti.Hyperboloid.kleinCoord_eq_hyperboloidToKlein, mem_kleinPolyhedron]
  exact ⟨fun c ↦ (TauCeti.Hyperboloid.mem_kleinHalfSpace_hyperboloidToKlein_iff _ _).mpr
      (corner_mem_hyperboloidHalfSpace_normal hu hab c),
    fun c ↦ (TauCeti.Hyperboloid.mem_kleinHalfSpace_hyperboloidToKlein_iff _ _).mpr
      (corner_mem_hyperboloidHalfSpace_hexNormal hu hab c)⟩

private lemma eq_sum_dualFaceVec_of_linearIndependent
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hn : LinearIndependent ℝ u)
    (X : ℝ × EuclideanSpace ℝ (Fin 3)) :
    X = ∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) • TauCeti.Hyperboloid.dualFaceVec u a := by
  apply (TauCeti.Hyperboloid.ambientCoordEquiv 3).injective
  have hdet := TauCeti.Hyperboloid.linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn
  set Y := X - ∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) • TauCeti.Hyperboloid.dualFaceVec u a
  have hzero :
      TauCeti.Hyperboloid.normalCoordMatrix u *ᵥ
        (TauCeti.Hyperboloid.lorentzDiag 3 *ᵥ TauCeti.Hyperboloid.ambientCoord Y) = 0 := by
    ext j
    have hrow : TauCeti.Hyperboloid.normalCoordMatrix u j =
        TauCeti.Hyperboloid.ambientCoord (u j) := by
      ext k; exact TauCeti.Hyperboloid.normalCoordMatrix_apply u j k
    rw [Matrix.mulVec, hrow, TauCeti.Hyperboloid.dotProduct_lorentzDiag_mulVec,
      TauCeti.lorentzForm_comm]
    simp only [Y, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply, smul_eq_mul,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hn]
    simp
  have h1 := congrArg ((TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹ *ᵥ ·) hzero
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec,
    mulVec_zero] at h1
  have h2 := congrArg (TauCeti.Hyperboloid.lorentzDiag 3 *ᵥ ·) h1
  rw [mulVec_mulVec, TauCeti.Hyperboloid.lorentzDiag_mul_self, one_mulVec, mulVec_zero] at h2
  rw [← TauCeti.Hyperboloid.ambientCoordEquiv_apply, map_sub] at h2
  exact sub_eq_zero.mp h2

private lemma dual_bipolar_sum_pos {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {X : ℝ × EuclideanSpace ℝ (Fin 3)} (hX_ne : X ≠ 0)
    (hα_nonneg : ∀ a, 0 ≤ -TauCeti.lorentzForm X (u a))
    (hβ_nonneg : ∀ a, 0 ≤ -TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)) :
    0 < ∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) *
      (-TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)) := by
  let α : Fin 4 → ℝ := fun a ↦ -TauCeti.lorentzForm X (u a)
  let β : Fin 4 → ℝ := fun a ↦ -TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)
  have hX_eq : X = ∑ a : Fin 4, α a • TauCeti.Hyperboloid.dualFaceVec u a :=
    eq_sum_dualFaceVec_of_linearIndependent hu.linearIndependent X
  have hsum_nonneg : 0 ≤ ∑ a : Fin 4, α a * β a :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hα_nonneg a) (hβ_nonneg a)
  refine lt_of_le_of_ne hsum_nonneg fun hzero ↦ ?_
  have hterm_zero (a : Fin 4) : α a * β a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (hα_nonneg b) (hβ_nonneg b)).mp
      hzero.symm a (Finset.mem_univ a)
  have hβ_eq (b : Fin 4) :
      β b * -(gramMatrix ℓ).det = ∑ a : Fin 4, α a * (gramMatrix ℓ).cofactor a b := by
    have hdet_pos : 0 < -(gramMatrix ℓ).det := by
      have hD := (mem_lengthSpace.mp hu.mem_lengthSpace).2; rw [gramNegDet_def] at hD; exact hD
    have hdet_ne : (gramMatrix ℓ).det ≠ 0 := by linarith
    have hβ_val : β b =
        -(∑ a : Fin 4, α a * ((gramMatrix ℓ).cofactor a b / (gramMatrix ℓ).det)) := by
      dsimp only [β]
      rw [hX_eq]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        TauCeti.Hyperboloid.lorentzForm_dualFaceVec_dualFaceVec hu.linearIndependent,
        hu.normalGramMatrix_eq]
    rw [hβ_val, neg_mul_neg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp [hdet_ne]
  set S : Finset (Fin 4) := Finset.univ.filter fun a : Fin 4 ↦ α a ≠ 0
  by_cases hcard3 : 3 ≤ S.card
  · have hcompl : (Finset.univ.filter fun a : Fin 4 ↦ α a = 0).card ≤ 1 := by
      have hdisj : Disjoint S (Finset.univ.filter fun a : Fin 4 ↦ α a = 0) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
      have hunion : S ∪ (Finset.univ.filter fun a : Fin 4 ↦ α a = 0) = Finset.univ := by
        ext a; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (α a) 0)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    obtain ⟨d, hd⟩ : ∃ d : Fin 4, ∀ e : Fin 4, e ≠ d → β e = 0 := by
      rcases Finset.card_le_one_iff_subset_singleton.mp hcompl with ⟨d, hd⟩
      refine ⟨d, fun e hed ↦ ?_⟩
      have hαe : α e ≠ 0 := fun h0 ↦ hed (Finset.mem_singleton.mp (hd (by simp [h0])))
      exact (mul_eq_zero.mp (hterm_zero e)).resolve_left hαe
    have hu_eq : u d = ∑ e : Fin 4, (-gramMatrix ℓ d e) •
        TauCeti.Hyperboloid.dualFaceVec u e := by
      simpa [hu.lorentzForm_eq] using eq_sum_dualFaceVec_of_linearIndependent
        hu.linearIndependent (u d)
    let Y := X - β d • u d
    have hY_dual (e : Fin 4) : TauCeti.lorentzForm Y (TauCeti.Hyperboloid.dualFaceVec u e) = 0 := by
      simp only [Y, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        TauCeti.lorentzForm_comm (u d),
        TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
      by_cases hed : e = d
      · subst hed; simp only [↓reduceIte, mul_neg_one, sub_neg_eq_add]; dsimp only [β]; ring
      · simp only [hed, ↓reduceIte, mul_zero, sub_zero]
        have hbe := hd e hed; dsimp only [β] at hbe; linarith
    have hY_ud : TauCeti.lorentzForm Y (u d) = 0 := by
      rw [hu_eq]
      simp only [map_sum, map_smul, smul_eq_mul, hY_dual, mul_zero, Finset.sum_const_zero]
    have hY_ud2 : TauCeti.lorentzForm Y (u d) = -α d - β d := by
      simp only [Y, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hu.lorentzForm_eq, gramMatrix_apply_same]
      dsimp only [α]; ring
    have hβd_zero : β d = 0 := by linarith [hα_nonneg d, hβ_nonneg d]
    have hall_β (e : Fin 4) : β e = 0 := by
      by_cases hed : e = d
      · rwa [hed]
      · exact hd e hed
    have hall_α (c : Fin 4) : α c = 0 := by
      have huc : u c = ∑ e : Fin 4, (-gramMatrix ℓ c e) •
          TauCeti.Hyperboloid.dualFaceVec u e := by
        simpa [hu.lorentzForm_eq] using eq_sum_dualFaceVec_of_linearIndependent
          hu.linearIndependent (u c)
      have hpair : TauCeti.lorentzForm X (u c) = 0 := by
        rw [huc]; simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun e _ ↦ by
          have he := hall_β e; dsimp only [β] at he
          rw [show TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u e) = 0 by linarith,
            mul_zero]
      dsimp only [α]; linarith
    exact hX_ne (by rw [hX_eq]; simp [hall_α])
  · push Not at hcard3
    have hS_nonempty : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall (a : Fin 4) : α a = 0 := by
        by_contra hne
        have : a ∈ S := by simp [S, hne]
        rw [hemp] at this; exact Finset.notMem_empty a this
      exact hX_ne (by rw [hX_eq]; simp [hall])
    rcases hS_nonempty with ⟨a, haS⟩
    have hαa : α a ≠ 0 := (Finset.mem_filter.mp haS).2
    have hβa : β a = 0 := (mul_eq_zero.mp (hterm_zero a)).resolve_left hαa
    by_cases hsub : S ⊆ {a}
    · have hall_other (e : Fin 4) (he : e ≠ a) : α e = 0 := by
        by_contra hne; exact he (Finset.mem_singleton.mp (hsub (by simp [S, hne])))
      have h0 := hβ_eq a
      rw [hβa, zero_mul, Finset.sum_eq_single a
        (fun e _ he ↦ by rw [hall_other e he, zero_mul]) (by simp)] at h0
      exact hαa ((mul_eq_zero.mp h0.symm).resolve_right (cofactor_gramMatrix_diag_neg ℓ a).ne)
    · obtain ⟨b, hbS, hba⟩ := Finset.not_subset.mp hsub
      rw [Finset.mem_singleton] at hba
      have hab : a ≠ b := Ne.symm hba
      have hαb : α b ≠ 0 := (Finset.mem_filter.mp hbS).2
      have hβb : β b = 0 := (mul_eq_zero.mp (hterm_zero b)).resolve_left hαb
      have hS_eq : S = {a, b} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro e he
          rcases eq_or_ne e a with rfl | hea
          · simp
          · rcases eq_or_ne e b with rfl | heb
            · simp
            · exfalso
              have hle3 : 3 ≤ S.card := by
                have hsub3 : ({a, b, e} : Finset (Fin 4)) ⊆ S := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                have hc3 : ({a, b, e} : Finset (Fin 4)).card = 3 := by
                  simp [hab, hea.symm, heb.symm]
                linarith [Finset.card_le_card hsub3]
              omega
        · have hab_sub : ({a, b} : Finset (Fin 4)) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard2 : 2 ≤ S.card := by
            rw [← Finset.card_pair hab]; exact Finset.card_le_card hab_sub
          rw [Finset.card_pair hab]; omega
      have hall_other (e : Fin 4) (hea : e ≠ a) (heb : e ≠ b) : α e = 0 := by
        by_contra hne
        have : e ∈ S := by simp [S, hne]
        rw [hS_eq] at this; simp [hea, heb] at this
      have eq_a : α a * (gramMatrix ℓ).cofactor a a + α b * (gramMatrix ℓ).cofactor b a = 0 := by
        have h0 := (hβ_eq a).symm
        rw [hβa, zero_mul, Finset.sum_eq_add a b hab
          (fun e _ ⟨hea, heb⟩ ↦ by rw [hall_other e hea heb, zero_mul])
          (by simp) (by simp)] at h0
        exact h0
      have eq_b : α a * (gramMatrix ℓ).cofactor a b + α b * (gramMatrix ℓ).cofactor b b = 0 := by
        have h0 := (hβ_eq b).symm
        rw [hβb, zero_mul, Finset.sum_eq_add a b hab
          (fun e _ ⟨hea, heb⟩ ↦ by rw [hall_other e hea heb, zero_mul])
          (by simp) (by simp)] at h0
        exact h0
      let cd := TauCeti.Hyperboloid.finFourCompl a b
      have hcd := TauCeti.Hyperboloid.finFourCompl_fst_ne_snd hab
      have hac := (TauCeti.Hyperboloid.finFourCompl_ne_left hab).1.symm
      have hbc := (TauCeti.Hyperboloid.finFourCompl_ne_left hab).2.symm
      have had := (TauCeti.Hyperboloid.finFourCompl_ne_right hab).1.symm
      have hbd := (TauCeti.Hyperboloid.finFourCompl_ne_right hab).2.symm
      have hjac := jacobi_gramMatrix_compl ℓ hab hac had hbc hbd hcd
      have hba_symm := (isSymm_gramMatrix ℓ).cofactor_apply a b
      have hdet2 : α a * ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b -
          (gramMatrix ℓ).cofactor a b ^ 2) = 0 := by
        rw [hba_symm] at eq_a
        linear_combination (gramMatrix ℓ).cofactor b b * eq_a -
          (gramMatrix ℓ).cofactor a b * eq_b
      rw [hjac] at hdet2
      have hjac_pos : 0 < gramNegDet ℓ * Real.sinh (edgeLen ℓ cd.1 cd.2) ^ 2 :=
        mul_pos (mem_lengthSpace.mp hu.mem_lengthSpace).2
          (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hcd)))
      exact hαa ((mul_eq_zero.mp hdet2).resolve_right hjac_pos.ne')

/-- For an admissible realization `u`, `kleinPolyhedron u ⊆ Metric.ball 0 1`. -/
theorem kleinPolyhedron_subset_ball {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    kleinPolyhedron u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro x hx
  rw [mem_kleinPolyhedron] at hx
  let X : ℝ × EuclideanSpace ℝ (Fin 3) := (1, x)
  have hX_ne : X ≠ 0 := fun h ↦ by have := congrArg Prod.fst h; norm_num [X] at this
  have hα (a : Fin 4) : 0 ≤ -TauCeti.lorentzForm X (u a) := by
    have h := TauCeti.Hyperboloid.mem_kleinHalfSpace.mp (hx.1 a); linarith
  have hβ (a : Fin 4) : 0 ≤ -TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a) := by
    have h := TauCeti.Hyperboloid.mem_kleinHalfSpace.mp (hx.2 a)
    rw [hexNormal_def, map_smul, smul_eq_mul] at h
    have hpos : 0 < (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
        (TauCeti.Hyperboloid.dualFaceVec u a)))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (lorentzForm_dualFaceVec_self_pos hu a))
    linarith [nonpos_of_mul_nonpos_right h hpos]
  have hX_eq := eq_sum_dualFaceVec_of_linearIndependent hu.linearIndependent X
  have hXX : TauCeti.lorentzForm X X =
      -∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) *
        (-TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)) := by
    calc TauCeti.lorentzForm X X
        = TauCeti.lorentzForm (∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) •
            TauCeti.Hyperboloid.dualFaceVec u a) X := by rw [← hX_eq]
      _ = ∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) *
            TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a) X := by
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = -∑ a : Fin 4, (-TauCeti.lorentzForm X (u a)) *
            (-TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [TauCeti.lorentzForm_comm _ X]; ring
  have hsum_pos := dual_bipolar_sum_pos hu hX_ne hα hβ
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm : ‖x‖ ^ 2 < 1 := by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hXX
    dsimp only [X] at hXX
    linarith
  exact (sq_lt_sq₀ (norm_nonneg x) zero_le_one).mp (by linarith)

/-- `kleinPolyhedron u` is compact for every admissible realization `u`. -/
theorem isCompact_kleinPolyhedron {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    IsCompact (kleinPolyhedron u) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    (isClosed_kleinPolyhedron u)
    ((kleinPolyhedron_subset_ball hu).trans Metric.ball_subset_closedBall)

theorem measurableSet_kleinPolyhedron (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    MeasurableSet (kleinPolyhedron u) := (isClosed_kleinPolyhedron u).measurableSet

/-- `kleinVolumeMeasure 3 (kleinPolyhedron u) < ⊤` for every admissible realization `u`. -/
theorem kleinVolumeMeasure_kleinPolyhedron_lt_top {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    TauCeti.Hyperboloid.kleinVolumeMeasure 3 (kleinPolyhedron u) < ⊤ := by
  have hint : IntegrableOn (TauCeti.Hyperboloid.kleinVolumeDensity 3) (kleinPolyhedron u)
      MeasureTheory.volume :=
    ((TauCeti.Hyperboloid.continuousOn_kleinVolumeDensity 3).mono
      (kleinPolyhedron_subset_ball hu)).integrableOn_compact (isCompact_kleinPolyhedron hu)
  rw [TauCeti.Hyperboloid.kleinVolumeMeasure_apply (measurableSet_kleinPolyhedron u)]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
    TauCeti.Hyperboloid.kleinVolumeDensity_nonneg 3 x)).mp hint.hasFiniteIntegral

/-- Strict positivity `0 < polyhedronVolume u` for every admissible realization `u`. -/
theorem polyhedronVolume_pos {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    0 < polyhedronVolume u := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  let v : Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))
    | 0 => hu.corner h01
    | 1 => hu.corner h02
    | 2 => hu.corner h03
    | 3 => hu.corner h10
  have hv_nondeg : TauCeti.Hyperboloid.IsNondegenerateSimplex v := by
    rw [TauCeti.Hyperboloid.isNondegenerateSimplex_iff, Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    dsimp only [v] at hg
    simp only [hu.coe_corner, cornerVec_def, edgeLen_comm ℓ 1 0] at hg
    have hs01 := (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos h01)).ne'
    have hs02 := (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos h02)).ne'
    have hs03 := (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos h03)).ne'
    let c0 := g 0 * (Real.sinh (edgeLen ℓ 0 1))⁻¹ * Real.cosh (edgeLen ℓ 0 1) +
      g 1 * (Real.sinh (edgeLen ℓ 0 2))⁻¹ * Real.cosh (edgeLen ℓ 0 2) +
      g 2 * (Real.sinh (edgeLen ℓ 0 3))⁻¹ * Real.cosh (edgeLen ℓ 0 3) +
      g 3 * (Real.sinh (edgeLen ℓ 0 1))⁻¹
    let c1 := g 0 * (Real.sinh (edgeLen ℓ 0 1))⁻¹ +
      g 3 * (Real.sinh (edgeLen ℓ 0 1))⁻¹ * Real.cosh (edgeLen ℓ 0 1)
    let c2 := g 1 * (Real.sinh (edgeLen ℓ 0 2))⁻¹
    let c3 := g 2 * (Real.sinh (edgeLen ℓ 0 3))⁻¹
    let c : Fin 4 → ℝ
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
    have hcomb : ∑ i : Fin 4, c i • u i = 0 := by
      rw [Fin.sum_univ_four]
      dsimp only [c, c0, c1, c2, c3]
      calc _ = g 0 • ((Real.sinh (edgeLen ℓ 0 1))⁻¹ • (Real.cosh (edgeLen ℓ 0 1) • u 0 + u 1)) +
            g 1 • ((Real.sinh (edgeLen ℓ 0 2))⁻¹ • (Real.cosh (edgeLen ℓ 0 2) • u 0 + u 2)) +
            g 2 • ((Real.sinh (edgeLen ℓ 0 3))⁻¹ • (Real.cosh (edgeLen ℓ 0 3) • u 0 + u 3)) +
            g 3 • ((Real.sinh (edgeLen ℓ 0 1))⁻¹ • (Real.cosh (edgeLen ℓ 0 1) • u 1 + u 0)) := by
            module
        _ = 0 := hg
    have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent c hcomb
    have hc0 : c0 = 0 := hc 0
    have hc1 : c1 = 0 := hc 1
    have hc2 : c2 = 0 := hc 2
    have hc3 : c3 = 0 := hc 3
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hc2).resolve_right (inv_ne_zero hs02)
    have hg2 : g 2 = 0 := (mul_eq_zero.mp hc3).resolve_right (inv_ne_zero hs03)
    dsimp only [c0, c1] at hc0 hc1
    simp only [hg1, hg2, zero_mul, add_zero] at hc0
    have hcs := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ 0 1)
    have hg3 : g 3 * Real.sinh (edgeLen ℓ 0 1) ^ 2 = 0 := by
      field_simp [hs01] at hc0 hc1
      linear_combination Real.cosh (edgeLen ℓ 0 1) * hc1 - hc0 - g 3 * hcs
    have hg3_zero : g 3 = 0 := (mul_eq_zero.mp hg3).resolve_right (pow_ne_zero 2 hs01)
    rw [hg3_zero] at hc1
    have hg0_zero : g 0 = 0 := by simpa [hs01] using hc1
    intro i; fin_cases i <;> assumption
  have hsub : TauCeti.Hyperboloid.kleinSimplexHull v ⊆ kleinPolyhedron u := by
    rw [TauCeti.Hyperboloid.kleinSimplexHull_def]
    refine convexHull_min ?_ (convex_kleinPolyhedron u)
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact kleinCoord_corner_mem_kleinPolyhedron hu h01
    | 1 => exact kleinCoord_corner_mem_kleinPolyhedron hu h02
    | 2 => exact kleinCoord_corner_mem_kleinPolyhedron hu h03
    | 3 => exact kleinCoord_corner_mem_kleinPolyhedron hu h10
  have hlt := TauCeti.Hyperboloid.simplexVolume_pos_iff.mpr hv_nondeg
  rw [TauCeti.Hyperboloid.simplexVolume_def] at hlt
  exact lt_of_lt_of_le hlt (measureReal_mono hsub (kleinVolumeMeasure_kleinPolyhedron_lt_top hu).ne)

/-! ### 2. Cholesky realization, Luo–Yang characterization, and sharpness witnesses -/

/-- Canonical Cholesky realization `choleskyNormals ℓ : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)` in
Minkowski `4`-space realizing `gramMatrix ℓ` whenever `ℓ ∈ lengthSpace`. -/
noncomputable def choleskyNormals (ℓ : Fin 6 → ℝ) : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)
  | 0 => (0, WithLp.toLp 2 ![1, 0, 0])
  | 1 => (Real.sinh (ℓ 0), WithLp.toLp 2 ![-Real.cosh (ℓ 0), 0, 0])
  | 2 =>
    ((Real.cosh (ℓ 0) * Real.cosh (ℓ 1) + Real.cosh (ℓ 3)) / Real.sinh (ℓ 0),
      WithLp.toLp 2 ![-Real.cosh (ℓ 1),
        Real.sqrt (-(gramMatrix ℓ).cofactor 3 3) / Real.sinh (ℓ 0), 0])
  | 3 =>
    ((Real.cosh (ℓ 0) * Real.cosh (ℓ 2) + Real.cosh (ℓ 4)) / Real.sinh (ℓ 0),
      WithLp.toLp 2 ![-Real.cosh (ℓ 2),
        (gramMatrix ℓ).cofactor 2 3 /
          (Real.sinh (ℓ 0) * Real.sqrt (-(gramMatrix ℓ).cofactor 3 3)),
        Real.sqrt (gramNegDet ℓ / -(gramMatrix ℓ).cofactor 3 3)])

theorem choleskyNormals_def (ℓ : Fin 6 → ℝ) (i : Fin 4) :
    choleskyNormals ℓ i =
      match i with
      | 0 => (0, WithLp.toLp 2 ![1, 0, 0])
      | 1 => (Real.sinh (ℓ 0), WithLp.toLp 2 ![-Real.cosh (ℓ 0), 0, 0])
      | 2 =>
        ((Real.cosh (ℓ 0) * Real.cosh (ℓ 1) + Real.cosh (ℓ 3)) / Real.sinh (ℓ 0),
          WithLp.toLp 2 ![-Real.cosh (ℓ 1),
            Real.sqrt (-(gramMatrix ℓ).cofactor 3 3) / Real.sinh (ℓ 0), 0])
      | 3 =>
        ((Real.cosh (ℓ 0) * Real.cosh (ℓ 2) + Real.cosh (ℓ 4)) / Real.sinh (ℓ 0),
          WithLp.toLp 2 ![-Real.cosh (ℓ 2),
            (gramMatrix ℓ).cofactor 2 3 /
              (Real.sinh (ℓ 0) * Real.sqrt (-(gramMatrix ℓ).cofactor 3 3)),
            Real.sqrt (gramNegDet ℓ / -(gramMatrix ℓ).cofactor 3 3)]) := by rfl

/-- Hyperbolic volume `volume ℓ` of the truncated hyperideal tetrahedron with edge lengths `ℓ`. -/
noncomputable def volume (ℓ : Fin 6 → ℝ) : ℝ := polyhedronVolume (choleskyNormals ℓ)

theorem volume_def (ℓ : Fin 6 → ℝ) : volume ℓ = polyhedronVolume (choleskyNormals ℓ) := by rfl

private lemma lorentzForm_fin3 (x y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.lorentzForm x y =
      x.2 0 * y.2 0 + x.2 1 * y.2 1 + x.2 2 * y.2 2 - x.1 * y.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := by rfl

private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := by rfl

private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := by rfl

/-- For every `ℓ ∈ lengthSpace`, `choleskyNormals ℓ` is an admissible geometric realization of
`ℓ`. -/
theorem isAdmissibleRealization_choleskyNormals {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    IsAdmissibleRealization ℓ (choleskyNormals ℓ) := by
  have ⟨hℓ_pos, hℓ_det⟩ := mem_lengthSpace.mp hℓ
  have hs0_pos : 0 < Real.sinh (ℓ 0) := Real.sinh_pos_iff.mpr (hℓ_pos 0)
  have hs0 : Real.sinh (ℓ 0) ≠ 0 := hs0_pos.ne'
  have hc33_pos : 0 < -(gramMatrix ℓ).cofactor 3 3 :=
    neg_pos.mpr (cofactor_gramMatrix_diag_neg ℓ 3)
  have hc33_ne : (gramMatrix ℓ).cofactor 3 3 ≠ 0 := (cofactor_gramMatrix_diag_neg ℓ 3).ne
  have hsc33 : Real.sqrt (-(gramMatrix ℓ).cofactor 3 3) ≠ 0 := (Real.sqrt_pos.mpr hc33_pos).ne'
  have hcs0 := Real.cosh_sq_sub_sinh_sq (ℓ 0)
  have hp00 : TauCeti.lorentzForm (choleskyNormals ℓ 0) (choleskyNormals ℓ 0) = 1 := by
    rw [lorentzForm_fin3, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]; ring
  have hp01 :
      TauCeti.lorentzForm (choleskyNormals ℓ 0) (choleskyNormals ℓ 1) = -Real.cosh (ℓ 0) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]; ring
  have hp02 :
      TauCeti.lorentzForm (choleskyNormals ℓ 0) (choleskyNormals ℓ 2) = -Real.cosh (ℓ 1) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]; ring
  have hp03 :
      TauCeti.lorentzForm (choleskyNormals ℓ 0) (choleskyNormals ℓ 3) = -Real.cosh (ℓ 2) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]; ring
  have hp11 : TauCeti.lorentzForm (choleskyNormals ℓ 1) (choleskyNormals ℓ 1) = 1 := by
    rw [lorentzForm_fin3, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    linear_combination hcs0
  have hp12 :
      TauCeti.lorentzForm (choleskyNormals ℓ 1) (choleskyNormals ℓ 2) = -Real.cosh (ℓ 3) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    field_simp [hs0]; ring
  have hp13 :
      TauCeti.lorentzForm (choleskyNormals ℓ 1) (choleskyNormals ℓ 3) = -Real.cosh (ℓ 4) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    field_simp [hs0]; ring
  have hp22 : TauCeti.lorentzForm (choleskyNormals ℓ 2) (choleskyNormals ℓ 2) = 1 := by
    rw [lorentzForm_fin3, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    rw [← sq (Real.sqrt _ / _), div_pow, Real.sq_sqrt hc33_pos.le,
      cofactor_gramMatrix_three_three]
    field_simp [hs0]; linear_combination (1 - Real.cosh (ℓ 1) ^ 2) * hcs0
  have hp23 :
      TauCeti.lorentzForm (choleskyNormals ℓ 2) (choleskyNormals ℓ 3) = -Real.cosh (ℓ 5) := by
    rw [lorentzForm_fin3, choleskyNormals_def, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    rw [cofactor_gramMatrix_two_three]
    field_simp [hs0, hsc33]
    linear_combination -(Real.cosh (ℓ 1) * Real.cosh (ℓ 2) + Real.cosh (ℓ 5)) * hcs0
  have hp33 : TauCeti.lorentzForm (choleskyNormals ℓ 3) (choleskyNormals ℓ 3) = 1 := by
    have hquot_nonneg : 0 ≤ gramNegDet ℓ / -(gramMatrix ℓ).cofactor 3 3 :=
      div_nonneg hℓ_det.le hc33_pos.le
    have hjac23 : (gramMatrix ℓ).cofactor 2 2 * (gramMatrix ℓ).cofactor 3 3 -
        (gramMatrix ℓ).cofactor 2 3 ^ 2 = gramNegDet ℓ * Real.sinh (ℓ 0) ^ 2 := by
      have he01 : edgeLen ℓ 0 1 = ℓ 0 := by simpa [edgePair_zero] using edgeLen_edgePair ℓ 0
      simpa [he01] using
        jacobi_gramMatrix_compl ℓ (a := 2) (b := 3) (c := 0) (d := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [lorentzForm_fin3, choleskyNormals_def]
    simp only [vec3_zero, vec3_one, vec3_two]
    rw [← sq (Real.sqrt (gramNegDet ℓ / _)), Real.sq_sqrt hquot_nonneg,
      ← sq (_ / (Real.sinh (ℓ 0) * _)), div_pow, mul_pow, Real.sq_sqrt hc33_pos.le]
    have hsub22 := cofactor_gramMatrix_two_two ℓ
    field_simp [hs0, hc33_ne]
    linear_combination hjac23 + (gramMatrix ℓ).cofactor 3 3 *
      (-hsub22 + (1 - Real.cosh (ℓ 2) ^ 2) * hcs0)
  have hgram (a b : Fin 4) :
      TauCeti.lorentzForm (choleskyNormals ℓ a) (choleskyNormals ℓ b) = gramMatrix ℓ a b := by
    rw [gramMatrix_def]
    match a, b with
    | 0, 0 => simpa using hp00
    | 0, 1 => simpa using hp01
    | 0, 2 => simpa using hp02
    | 0, 3 => simpa using hp03
    | 1, 0 => rw [TauCeti.lorentzForm_comm]; simpa using hp01
    | 1, 1 => simpa using hp11
    | 1, 2 => simpa using hp12
    | 1, 3 => simpa using hp13
    | 2, 0 => rw [TauCeti.lorentzForm_comm]; simpa using hp02
    | 2, 1 => rw [TauCeti.lorentzForm_comm]; simpa using hp12
    | 2, 2 => simpa using hp22
    | 2, 3 => simpa using hp23
    | 3, 0 => rw [TauCeti.lorentzForm_comm]; simpa using hp03
    | 3, 1 => rw [TauCeti.lorentzForm_comm]; simpa using hp13
    | 3, 2 => rw [TauCeti.lorentzForm_comm]; simpa using hp23
    | 3, 3 => simpa using hp33
  have hlin : LinearIndependent ℝ (choleskyNormals ℓ) := by
    rw [TauCeti.Hyperboloid.linearIndependent_iff_det_normalCoordMatrix_ne_zero]
    intro hdet0
    have hG := TauCeti.Hyperboloid.det_normalGramMatrix (choleskyNormals ℓ)
    have hG_eq : TauCeti.Hyperboloid.normalGramMatrix (choleskyNormals ℓ) = gramMatrix ℓ := by
      ext a b; rw [TauCeti.Hyperboloid.normalGramMatrix_apply, hgram a b]
    rw [hG_eq, hdet0] at hG
    have hD := hℓ_det; rw [gramNegDet_def] at hD; linarith
  rw [isAdmissibleRealization_iff]
  refine ⟨hℓ_pos, hlin, hgram, ?_⟩
  intro a b hab
  rw [TauCeti.mem_hyperboloid]
  have hsab_pos : 0 < Real.sinh (edgeLen ℓ a b) :=
    Real.sinh_pos_iff.mpr (edgeLen_pos hℓ_pos hab)
  refine ⟨?_, ?_⟩
  · rw [cornerVec_def]
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    refine mul_pos (inv_pos.mpr hsab_pos) ?_
    have ht_pos (i : Fin 4) (hi : i ≠ 0) : 0 < (choleskyNormals ℓ i).1 := by
      fin_cases i
      · exact absurd rfl hi
      · exact hs0_pos
      · refine div_pos ?_ hs0_pos
        nlinarith [Real.one_le_cosh (ℓ 0), Real.one_le_cosh (ℓ 1), Real.one_le_cosh (ℓ 3)]
      · refine div_pos ?_ hs0_pos
        nlinarith [Real.one_le_cosh (ℓ 0), Real.one_le_cosh (ℓ 2), Real.one_le_cosh (ℓ 4)]
    have ht_nonneg (i : Fin 4) : 0 ≤ (choleskyNormals ℓ i).1 := by
      fin_cases i
      · simp [choleskyNormals_def]
      · exact (ht_pos 1 (by decide)).le
      · exact (ht_pos 2 (by decide)).le
      · exact (ht_pos 3 (by decide)).le
    by_cases ha0 : a = 0
    · subst ha0
      have hb_pos := ht_pos b hab.symm
      simp only [choleskyNormals_def, mul_zero, zero_add]; exact hb_pos
    · nlinarith [ht_pos a ha0, ht_nonneg b, Real.one_le_cosh (edgeLen ℓ a b)]
  · rw [← neg_eq_iff_eq_neg.mpr (TauCeti.lorentzForm_self (cornerVec ℓ (choleskyNormals ℓ) a b)),
      lorentzForm_cornerVec_left, TauCeti.lorentzForm_comm (choleskyNormals ℓ a),
      TauCeti.lorentzForm_comm (choleskyNormals ℓ b), lorentzForm_cornerVec_left,
      lorentzForm_cornerVec_left, hgram, hgram, hgram, hgram,
      gramMatrix_apply_same, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ hab, gramMatrix_apply_of_ne ℓ hab.symm, edgeLen_comm ℓ b a]
    have hcs := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ a b)
    field_simp [hsab_pos.ne']; linear_combination hcs

/-- Strict positivity `0 < volume ℓ` for every `ℓ ∈ lengthSpace`. -/
theorem volume_pos {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) : 0 < volume ℓ :=
  polyhedronVolume_pos (isAdmissibleRealization_choleskyNormals hℓ)

/-- **Strict vertex-triangle angle sum**: for `ℓ ∈ lengthSpace` and any vertex `i` with
complementary triple `(j, k, h)`, `dihedralAngle ℓ i j + dihedralAngle ℓ i k + dihedralAngle ℓ i h
< π`. -/
theorem dihedralAngle_sum_lt_pi {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) {i j k h : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    dihedralAngle ℓ i j + dihedralAngle ℓ i k + dihedralAngle ℓ i h < Real.pi := by
  have hu := isAdmissibleRealization_choleskyNormals hℓ
  have hnc := isNoncollinearTriple_corner_vertex hu hij hik hih hjk hjh hkh
  have h1 := hyperboloidAngle_corner_vertex hu hik hih hij hkh hjk.symm hjh.symm
  have h2 := hyperboloidAngle_corner_vertex hu hih hij hik hjh.symm hkh.symm hjk
  have h3 := hyperboloidAngle_corner_vertex hu hij hik hih hjk hjh hkh
  linarith [TauCeti.Hyperboloid.hyperboloidAngle_sum_lt_pi hnc]

/-- Predicate stating that the truncated vertex triangle at `i` with complementary vertices
`(j, k, h)` obeys all three strict triangle inequalities. -/
def IsStrictVertexTriangle (ℓ : Fin 6 → ℝ) (i j k h : Fin 4) : Prop :=
  vertexEdgeLength ℓ i j k < vertexEdgeLength ℓ i j h + vertexEdgeLength ℓ i k h ∧
    vertexEdgeLength ℓ i j h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i k h ∧
    vertexEdgeLength ℓ i k h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i j h

theorem isStrictVertexTriangle_def (ℓ : Fin 6 → ℝ) (i j k h : Fin 4) :
    IsStrictVertexTriangle ℓ i j k h =
      (vertexEdgeLength ℓ i j k < vertexEdgeLength ℓ i j h + vertexEdgeLength ℓ i k h ∧
        vertexEdgeLength ℓ i j h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i k h ∧
        vertexEdgeLength ℓ i k h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i j h) := by rfl

@[simp, grind =]
theorem isStrictVertexTriangle_iff {ℓ : Fin 6 → ℝ} {i j k h : Fin 4} :
    IsStrictVertexTriangle ℓ i j k h ↔
      vertexEdgeLength ℓ i j k < vertexEdgeLength ℓ i j h + vertexEdgeLength ℓ i k h ∧
        vertexEdgeLength ℓ i j h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i k h ∧
        vertexEdgeLength ℓ i k h < vertexEdgeLength ℓ i j k + vertexEdgeLength ℓ i j h := Iff.rfl

/-- **Luo–Yang realizability equivalence (admissible realization ↔ `lengthSpace`)**. -/
theorem exists_isAdmissibleRealization_iff_mem_lengthSpace {ℓ : Fin 6 → ℝ} :
    (∃ u, IsAdmissibleRealization ℓ u) ↔ ℓ ∈ lengthSpace :=
  ⟨fun ⟨_, hu⟩ ↦ hu.mem_lengthSpace, fun hℓ ↦ ⟨choleskyNormals ℓ,
    isAdmissibleRealization_choleskyNormals hℓ⟩⟩

/-- **Luo–Yang vertex-triangle equivalence (all four vertex triangles)**. -/
theorem mem_lengthSpace_iff_forall_vertex_triangle {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) :
    ℓ ∈ lengthSpace ↔
      ∀ i j k h : Fin 4, i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
        IsStrictVertexTriangle ℓ i j k h := by
  constructor
  · intro hℓ i j k h hij hik hih hjk hjh hkh
    rw [isStrictVertexTriangle_iff, ← triangleRadical_pos_iff
      (vertexEdgeLength_pos hpos hij hik) (vertexEdgeLength_pos hpos hij hih)
      (vertexEdgeLength_pos hpos hik hih),
      triangleRadical_vertexEdgeLength hpos hij hik hih hjk hjh hkh]
    exact div_pos (mem_lengthSpace.mp hℓ).2 (mul_pos
      (mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hij)))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hik))))
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hih))))
  · intro hall
    rw [mem_lengthSpace]
    refine ⟨hpos, ?_⟩
    have h0 := hall 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [isStrictVertexTriangle_iff, ← triangleRadical_pos_iff
      (vertexEdgeLength_pos hpos (by decide) (by decide))
      (vertexEdgeLength_pos hpos (by decide) (by decide))
      (vertexEdgeLength_pos hpos (by decide) (by decide)),
      triangleRadical_vertexEdgeLength hpos (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at h0
    have hden : 0 < Real.sinh (edgeLen ℓ 0 1) ^ 2 * Real.sinh (edgeLen ℓ 0 2) ^ 2 *
        Real.sinh (edgeLen ℓ 0 3) ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos (by decide))))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos (by decide)))))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos (by decide))))
    exact (div_pos_iff_of_pos_right hden).mp h0

/-- **Luo–Yang single-vertex criterion**: `ℓ ∈ lengthSpace` iff *some* truncated vertex triangle
satisfies the strict triangle inequalities. -/
theorem mem_lengthSpace_iff_exists_vertex_triangle {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) :
    ℓ ∈ lengthSpace ↔
      ∃ i j k h : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h ∧
        IsStrictVertexTriangle ℓ i j k h := by
  constructor
  · intro hℓ
    exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      (mem_lengthSpace_iff_forall_vertex_triangle hpos).mp hℓ 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rintro ⟨i, j, k, h, hij, hik, hih, hjk, hjh, hkh, htri⟩
    rw [mem_lengthSpace]
    refine ⟨hpos, ?_⟩
    rw [isStrictVertexTriangle_iff, ← triangleRadical_pos_iff
      (vertexEdgeLength_pos hpos hij hik) (vertexEdgeLength_pos hpos hij hih)
      (vertexEdgeLength_pos hpos hik hih),
      triangleRadical_vertexEdgeLength hpos hij hik hih hjk hjh hkh] at htri
    have hden : 0 < Real.sinh (edgeLen ℓ i j) ^ 2 * Real.sinh (edgeLen ℓ i k) ^ 2 *
        Real.sinh (edgeLen ℓ i h) ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hij)))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hik))))
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (edgeLen_pos hpos hih)))
    exact (div_pos_iff_of_pos_right hden).mp htri

/-- **Luo–Yang four-way characterization (`List.TFAE`)**. -/
theorem luo_yang_tfae {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) :
    List.TFAE
      [∃ u, IsAdmissibleRealization ℓ u,
        0 < gramNegDet ℓ,
        ∀ i j k h : Fin 4, i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
          IsStrictVertexTriangle ℓ i j k h,
        ∃ i j k h : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h ∧
          IsStrictVertexTriangle ℓ i j k h] := by
  have h12 : (∃ u, IsAdmissibleRealization ℓ u) ↔ 0 < gramNegDet ℓ := by
    rw [exists_isAdmissibleRealization_iff_mem_lengthSpace, mem_lengthSpace]
    exact ⟨And.right, fun h ↦ ⟨hpos, h⟩⟩
  have h23 : 0 < gramNegDet ℓ ↔
      ∀ i j k h : Fin 4, i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
        IsStrictVertexTriangle ℓ i j k h := by
    rw [← mem_lengthSpace_iff_forall_vertex_triangle hpos, mem_lengthSpace]
    exact ⟨fun h ↦ ⟨hpos, h⟩, And.right⟩
  have h24 : 0 < gramNegDet ℓ ↔
      ∃ i j k h : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h ∧
        IsStrictVertexTriangle ℓ i j k h := by
    rw [← mem_lengthSpace_iff_exists_vertex_triangle hpos, mem_lengthSpace]
    exact ⟨fun h ↦ ⟨hpos, h⟩, And.right⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Regular hyperideal tetrahedron edge lengths `ℓ_e = arcosh 2` for all six edges. -/
noncomputable def regularLengths : Fin 6 → ℝ := fun _ ↦ Real.arcosh 2

theorem regularLengths_def : regularLengths = fun _ : Fin 6 ↦ Real.arcosh 2 := by rfl

@[simp, grind =]
theorem regularLengths_apply (e : Fin 6) : regularLengths e = Real.arcosh 2 := by rfl

/-- `gramNegDet regularLengths = 135`. -/
theorem gramNegDet_regularLengths : gramNegDet regularLengths = 135 := by
  rw [gramNegDet_eq]
  simp only [regularLengths_apply, Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- `regularLengths` belongs to `lengthSpace`. -/
theorem regularLengths_mem_lengthSpace : regularLengths ∈ lengthSpace :=
  mem_lengthSpace.mpr
    ⟨fun _ ↦ Real.arcosh_pos (by norm_num), by rw [gramNegDet_regularLengths]; norm_num⟩

/-- Every dihedral angle of `regularLengths` equals `arccos (2 / 3)`. -/
theorem dihedralMap_regularLengths (e : Fin 6) :
    dihedralMap regularLengths e = Real.arccos (2 / 3) := by
  have h2 : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)
  have hcof_diag (i : Fin 4) : (gramMatrix regularLengths).cofactor i i = -27 := by
    match i with
    | 0 => rw [cofactor_gramMatrix_zero_zero]; simp [h2]; norm_num
    | 1 => rw [cofactor_gramMatrix_one_one]; simp [h2]; norm_num
    | 2 => rw [cofactor_gramMatrix_two_two]; simp [h2]; norm_num
    | 3 => rw [cofactor_gramMatrix_three_three]; simp [h2]; norm_num
  have hsqrt27 : Real.sqrt ((-27 : ℝ) * (-27)) = 27 := by
    rw [show (-27 : ℝ) * (-27) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hel (a b : Fin 4) (hab : a ≠ b) : edgeLen regularLengths a b = Real.arcosh 2 := by
    rw [edgeLen_of_ne _ hab, regularLengths_apply]
  have hcof_off {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      (gramMatrix regularLengths).cofactor a b = 18 := by
    rw [cofactor_gramMatrix_offDiag_eq regularLengths hab hac had hbc hbd hcd,
      hel a b hab, hel a c hac, hel b c hbc, hel a d had, hel b d hbd, hel c d hcd, h2]
    norm_num
  have hangle {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      dihedralAngle regularLengths c d = Real.arccos (2 / 3) := by
    rw [dihedralAngle_of_compl regularLengths hab hac had hbc hbd hcd,
      hcof_off hab hac had hbc hbd hcd, hcof_diag a, hcof_diag b, hsqrt27]
    norm_num
  rw [dihedralMap_apply]
  fin_cases e
  · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, edgePair_zero]
    exact hangle (a := 2) (b := 3) (c := 0) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, edgePair_one]
    exact hangle (a := 1) (b := 3) (c := 0) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, edgePair_two]
    exact hangle (a := 1) (b := 2) (c := 0) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, edgePair_three]
    exact hangle (a := 0) (b := 3) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, edgePair_four]
    exact hangle (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, edgePair_five]
    exact hangle (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- One-edge deformation family `oneEdgeFamily c` setting edge `0` to `arcosh c` and the remaining
five edges to `arcosh 2`. -/
noncomputable def oneEdgeFamily (c : ℝ) : Fin 6 → ℝ :=
  fun e ↦ if e = 0 then Real.arcosh c else Real.arcosh 2

theorem oneEdgeFamily_def (c : ℝ) :
    oneEdgeFamily c = fun e : Fin 6 ↦ if e = 0 then Real.arcosh c else Real.arcosh 2 := by rfl

@[simp, grind =]
theorem oneEdgeFamily_zero (c : ℝ) : oneEdgeFamily c 0 = Real.arcosh c := by rfl

@[simp]
theorem oneEdgeFamily_of_ne_zero (c : ℝ) {e : Fin 6} (he : e ≠ 0) :
    oneEdgeFamily c e = Real.arcosh 2 := by
  rw [oneEdgeFamily_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h he

theorem oneEdgeFamily_pos {c : ℝ} (hc : 1 < c) (e : Fin 6) : 0 < oneEdgeFamily c e := by
  by_cases he : e = 0
  · subst he; rw [oneEdgeFamily_zero]; exact Real.arcosh_pos hc
  · rw [oneEdgeFamily_of_ne_zero c he]; exact Real.arcosh_pos (by norm_num)

/-- Quadratic formula `gramNegDet (oneEdgeFamily c) = -3 c² + 48 c + 51` for `1 ≤ c`. -/
theorem gramNegDet_oneEdgeFamily {c : ℝ} (hc : 1 ≤ c) :
    gramNegDet (oneEdgeFamily c) = -3 * c ^ 2 + 48 * c + 51 := by
  rw [gramNegDet_eq]
  have hc_cosh : Real.cosh (Real.arcosh c) = c := Real.cosh_arcosh hc
  have h2_cosh : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)
  simp only [oneEdgeFamily_zero, oneEdgeFamily_of_ne_zero c (by decide : (1 : Fin 6) ≠ 0),
    oneEdgeFamily_of_ne_zero c (by decide : (2 : Fin 6) ≠ 0),
    oneEdgeFamily_of_ne_zero c (by decide : (3 : Fin 6) ≠ 0),
    oneEdgeFamily_of_ne_zero c (by decide : (4 : Fin 6) ≠ 0),
    oneEdgeFamily_of_ne_zero c (by decide : (5 : Fin 6) ≠ 0), hc_cosh, h2_cosh]
  ring

/-- Boundary degeneration witness: `gramNegDet (oneEdgeFamily 17) = 0`. -/
theorem gramNegDet_oneEdgeFamily_seventeen : gramNegDet (oneEdgeFamily 17) = 0 := by
  rw [gramNegDet_oneEdgeFamily (by norm_num)]; norm_num

/-- Non-realizable positive witness: `gramNegDet (oneEdgeFamily 18) = -57 < 0`. -/
theorem gramNegDet_oneEdgeFamily_eighteen : gramNegDet (oneEdgeFamily 18) = -57 := by
  rw [gramNegDet_oneEdgeFamily (by norm_num)]; norm_num

/-- Sharpness of `0 < gramNegDet ℓ`: `oneEdgeFamily 18` has positive edge lengths yet admits no
admissible Lorentzian realization. -/
theorem not_exists_isAdmissibleRealization_oneEdgeFamily_eighteen :
    ¬ ∃ u, IsAdmissibleRealization (oneEdgeFamily 18) u := by
  rw [exists_isAdmissibleRealization_iff_mem_lengthSpace,
    mem_lengthSpace, gramNegDet_oneEdgeFamily_eighteen]
  norm_num

end HyperidealTetrahedron
