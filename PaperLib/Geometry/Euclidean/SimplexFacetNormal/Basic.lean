module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness
public import PaperLib.Geometry.Euclidean.TripleCross

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Simplex Facet Normals, Minkowski Closure, and Hyper-Cross Hyperplane Normals

Outward unit facet normals `PaperLib.Affine.Simplex.facetUnitNormal` and facet-volume-weighted
outward facet normals `PaperLib.Affine.Simplex.facetNormal` of nondegenerate `n`-simplices in
arbitrary real inner product torsors, general-dimension Minkowski facet-normal closure,
metric-and-orientation uniqueness of facet normals, the `(m + 1)`-dimensional `m`-ary
`PaperLib.Matrix.hyperCross` operator over commutative rings, the edge-determinant simplex volume
formula in `EuclideanSpace ℝ (Fin d)`, codimension-one hyperplane normals via
`PaperLib.Matrix.hyperCross`, their bridge identification with `facetNormal`, and canonical
`4`-simplex benchmark witnesses on `Affine.Simplex.stdEuclideanSimplex 4`.

## Main declarations

- `PaperLib.Affine.Simplex.facetUnitNormal`, `PaperLib.Affine.Simplex.facetNormal`,
  `PaperLib.Affine.Simplex.norm_facetUnitNormal`, `PaperLib.Affine.Simplex.norm_facetNormal`,
  `PaperLib.Affine.Simplex.inner_facetNormal_vsub_points`,
  `PaperLib.Affine.Simplex.sum_facetNormal`,
  `PaperLib.Affine.Simplex.facetNormal_eq_of_ortho_of_norm_of_inner_pos`.
- `PaperLib.Matrix.hyperCross`, `PaperLib.Matrix.hyperCrossAlternating`,
  `PaperLib.Matrix.hyperCross_eq_neg_one_pow_mul_det`, `PaperLib.Matrix.dotProduct_hyperCross`,
  `PaperLib.Matrix.dotProduct_hyperCross_self`,
  `PaperLib.Matrix.hyperCross_fin_three_eq_tripleCross`.
- `PaperLib.Affine.Simplex.volume_eq_abs_det_div_factorial`,
  `PaperLib.Affine.Simplex.unorientedHyperplaneNormal`,
  `PaperLib.Affine.Simplex.hyperplaneNormal`,
  `PaperLib.Affine.Simplex.norm_unorientedHyperplaneNormal`,
  `PaperLib.Affine.Simplex.norm_hyperplaneNormal`,
  `PaperLib.Affine.Simplex.inner_hyperplaneNormal_pos_of_notMem`,
  `PaperLib.Affine.Simplex.faceOpposite_hyperplaneNormal_eq_facetNormal`.
- `PaperLib.Affine.Simplex.stdEuclideanSimplex_volume`,
  `PaperLib.Affine.Simplex.stdEuclideanSimplex_four_volume`,
  `PaperLib.Affine.Simplex.norm_stdEuclideanSimplex_four_facetNormal_zero`,
  `PaperLib.Affine.Simplex.norm_stdEuclideanSimplex_four_facetNormal_succ`,
  `PaperLib.Affine.Simplex.stdEuclideanSimplex_four_faceOpposite_zero_unorientedHyperplaneNormal`,
  `PaperLib.Affine.Simplex.stdEuclideanSimplex_four_faceOpposite_succ_unorientedHyperplaneNormal`.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press (2013),
  DOI `10.1017/cbo9781139003858`.
- B. Grünbaum, *Convex Polytopes*, Springer (2003), DOI `10.1007/978-1-4613-0019-9`.
- D. Hug, E. Lutwak, D. Yang, and G. Zhang, "On the Lp Minkowski Problem for Polytopes",
  *Discrete & Computational Geometry* (2005), DOI `10.1007/s00454-004-1149-8`.
- D. A. Klain, "A short proof of Hadwiger's characterization theorem", *Mathematika* (1995),
  DOI `10.1112/s0025579300014625`.
- H. Groemer, "On the extension of additive functionals on classes of convex sets",
  *Pacific Journal of Mathematics* (1978), DOI `10.2140/pjm.1978.75.397`.

All results are proved under standard Lean axioms.
-/

public section

open scoped _root_.Matrix RealInnerProductSpace

namespace PaperLib.Affine.Simplex

open _root_.Affine (Simplex)
open _root_.Affine.Simplex

/-! ### 1. General `n`-dimensional outward facet normals and Minkowski closure -/

section FacetNormal

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- The outward unit normal vector `-(s.height i • s.barycentricGrad i)` to the facet opposite
vertex `i` of a nondegenerate `n`-simplex `s` (`n ≥ 1`), lying in
`vectorSpan ℝ (Set.range s.points)` and pointing from `s.points i` toward `s.altitudeFoot i`. -/
noncomputable def facetUnitNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : V :=
  -(s.height i • s.barycentricGrad i)

/-- Definitional unfolding of `PaperLib.Affine.Simplex.facetUnitNormal`. -/
theorem facetUnitNormal_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    facetUnitNormal s i = -(s.height i • s.barycentricGrad i) := by rfl

/-- The facet-volume-weighted outward normal vector `-((n * s.volume) • s.barycentricGrad i)` to
the facet opposite vertex `i` of a nondegenerate `n`-simplex `s` (`n ≥ 1`). -/
noncomputable def facetNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : V :=
  -(((n : ℝ) * s.volume) • s.barycentricGrad i)

/-- Definitional unfolding of `PaperLib.Affine.Simplex.facetNormal`. -/
theorem facetNormal_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    facetNormal s i = -(((n : ℝ) * s.volume) • s.barycentricGrad i) := by rfl

/-- The outward unit facet normal equals `(s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i)`. -/
theorem facetUnitNormal_eq_inv_height_smul_vsub {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) :
    facetUnitNormal s i = (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i) := by
  rw [facetUnitNormal_def, barycentricGrad_def, smul_smul, ← smul_neg, neg_vsub_eq_vsub_rev]
  congr 1
  have hh : s.height i ≠ 0 := (s.height_pos i).ne'
  field_simp

/-- The weighted outward facet normal equals `(s.faceOpposite i).volume • facetUnitNormal s i`. -/
theorem facetNormal_eq_volume_smul_facetUnitNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : facetNormal s i = (s.faceOpposite i).volume • facetUnitNormal s i := by
  rw [facetNormal_def, facetUnitNormal_def, smul_neg, smul_smul, s.volume_eq i]; congr 2
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- Every outward unit facet normal has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_facetUnitNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    ‖facetUnitNormal s i‖ = 1 := by
  rw [facetUnitNormal_def, norm_neg, norm_smul, Real.norm_of_nonneg (s.height_pos i).le,
    norm_barycentricGrad, mul_inv_cancel₀ (s.height_pos i).ne']

/-- The norm of `facetNormal s i` equals the `(n - 1)`-volume of the opposite facet
`s.faceOpposite i`. -/
@[simp, grind =]
theorem norm_facetNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    ‖facetNormal s i‖ = (s.faceOpposite i).volume := by
  rw [facetNormal_eq_volume_smul_facetUnitNormal, norm_smul,
    Real.norm_of_nonneg (s.faceOpposite i).volume_pos.le, norm_facetUnitNormal, mul_one]

/-- Every outward unit facet normal of a simplex is nonzero. -/
theorem facetUnitNormal_ne_zero {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    facetUnitNormal s i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_facetUnitNormal]; exact one_ne_zero

/-- Every weighted outward facet normal of a simplex is nonzero. -/
theorem facetNormal_ne_zero {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    facetNormal s i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_facetNormal]; exact (s.faceOpposite i).volume_pos.ne'

/-- Every outward unit facet normal lies in `vectorSpan ℝ (Set.range s.points)`. -/
theorem facetUnitNormal_mem_vectorSpan {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : facetUnitNormal s i ∈ vectorSpan ℝ (Set.range s.points) := by
  rw [facetUnitNormal_def]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (s.barycentricGrad_mem_vectorSpan i))

/-- Every weighted outward facet normal lies in `vectorSpan ℝ (Set.range s.points)`. -/
theorem facetNormal_mem_vectorSpan {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : facetNormal s i ∈ vectorSpan ℝ (Set.range s.points) := by
  rw [facetNormal_def]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (s.barycentricGrad_mem_vectorSpan i))

/-- The outward unit facet normal `facetUnitNormal s i` is orthogonal to the direction subspace of
the opposite facet `s.faceOpposite i`. -/
theorem facetUnitNormal_mem_faceOpposite_orthogonal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) :
    facetUnitNormal s i ∈ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
  rw [facetUnitNormal_eq_inv_height_smul_vsub]
  exact Submodule.smul_mem _ _
    (EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i))

/-- The weighted outward facet normal `facetNormal s i` is orthogonal to the direction subspace of
the opposite facet `s.faceOpposite i`. -/
theorem facetNormal_mem_faceOpposite_orthogonal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) :
    facetNormal s i ∈ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
  rw [facetNormal_eq_volume_smul_facetUnitNormal]
  exact Submodule.smul_mem _ _ (facetUnitNormal_mem_faceOpposite_orthogonal s i)

/-- Pairing `facetNormal s i` with any vertex difference `s.points k -ᵥ s.points j` yields
`(n * s.volume) * (δ_{ji} - δ_{ki})`. -/
@[simp]
theorem inner_facetNormal_vsub_points {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j k : Fin (n + 1)) :
    ⟪facetNormal s i, s.points k -ᵥ s.points j⟫ =
      ((n : ℝ) * s.volume) * ((if j = i then 1 else 0) - (if k = i then 1 else 0)) := by
  rw [facetNormal_def, inner_neg_left, real_inner_smul_left, inner_barycentricGrad_vsub_points]
  ring

/-- Pairing `facetNormal s i` with an outward edge `s.points k -ᵥ s.points i` (`k ≠ i`) equals
`n * s.volume`. -/
theorem inner_facetNormal_edge_of_ne {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {i k : Fin (n + 1)} (hk : k ≠ i) :
    ⟪facetNormal s i, s.points k -ᵥ s.points i⟫ = (n : ℝ) * s.volume := by simp [hk]

/-- Pairing `facetNormal s i` with any outward edge `s.points k -ᵥ s.points i` (`k ≠ i`) is
strictly positive. -/
theorem inner_facetNormal_edge_pos {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {i k : Fin (n + 1)} (hk : k ≠ i) : 0 < ⟪facetNormal s i, s.points k -ᵥ s.points i⟫ := by
  rw [inner_facetNormal_edge_of_ne s hk]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  positivity

/-- Pairing `facetNormal s i` with any edge `s.points k -ᵥ s.points j` tangent to the opposite
facet (`j ≠ i`, `k ≠ i`) vanishes. -/
theorem inner_facetNormal_tangent_eq_zero {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {i j k : Fin (n + 1)} (hj : j ≠ i) (hk : k ≠ i) :
    ⟪facetNormal s i, s.points k -ᵥ s.points j⟫ = 0 := by simp [hj, hk]

/-- The `i`-th altitude height of `s` equals `⟪facetNormal s i, s.points k -ᵥ s.points i⟫` divided
by `‖facetNormal s i‖` for any vertex `k ≠ i`. -/
theorem height_eq_inner_facetNormal_div_norm {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {i k : Fin (n + 1)} (hk : k ≠ i) :
    s.height i = ⟪facetNormal s i, s.points k -ᵥ s.points i⟫ / ‖facetNormal s i‖ := by
  rw [inner_facetNormal_edge_of_ne s hk, norm_facetNormal, s.volume_eq i]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hfv : (s.faceOpposite i).volume ≠ 0 := (s.faceOpposite i).volume_pos.ne'
  field_simp

/-- **Minkowski facet-normal closure.** For every `n`-simplex `s` (`n ≥ 1`), the sum of its
facet-volume-weighted outward facet normals vanishes. -/
@[simp]
theorem sum_facetNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    ∑ i : Fin (n + 1), facetNormal s i = 0 := by
  simp_rw [facetNormal_def, Finset.sum_neg_distrib, ← Finset.smul_sum,
    sum_barycentricGrad, smul_zero, neg_zero]

/-- **Minkowski closure for outward unit facet normals.** The facet-volume-weighted sum of the
outward unit facet normals of any `n`-simplex (`n ≥ 1`) vanishes. -/
theorem sum_volume_smul_facetUnitNormal {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    ∑ i : Fin (n + 1), (s.faceOpposite i).volume • facetUnitNormal s i = 0 := by
  simp_rw [← facetNormal_eq_volume_smul_facetUnitNormal, sum_facetNormal]

/-- Reindexing vertices permutes outward unit facet normals by `e.symm`. -/
@[simp]
theorem facetUnitNormal_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    facetUnitNormal (s.reindex e) i = facetUnitNormal s (e.symm i) := by
  rw [facetUnitNormal_def, facetUnitNormal_def, height_reindex, Function.comp_apply,
    barycentricGrad_reindex]

/-- Reindexing vertices permutes weighted outward facet normals by `e.symm`. -/
@[simp]
theorem facetNormal_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    facetNormal (s.reindex e) i = facetNormal s (e.symm i) := by
  have hnm : n = m := by simpa using Fin.equiv_iff_eq.mp ⟨e⟩
  subst hnm
  rw [facetNormal_def, facetNormal_def, volume_reindex, barycentricGrad_reindex]

/-- Affine isometries push forward outward unit facet normals via their linear isometry part. -/
@[simp]
theorem facetUnitNormal_map {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂)
    (i : Fin (n + 1)) :
    facetUnitNormal (s.map f.toAffineMap f.injective) i =
      f.linearIsometry (facetUnitNormal s i) := by
  rw [facetUnitNormal_def, facetUnitNormal_def, height_map, barycentricGrad_map, map_neg, map_smul]

/-- Affine isometries push forward weighted outward facet normals via their linear isometry part. -/
@[simp]
theorem facetNormal_map {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂)
    (i : Fin (n + 1)) :
    facetNormal (s.map f.toAffineMap f.injective) i =
      f.linearIsometry (facetNormal s i) := by
  rw [facetNormal_def, facetNormal_def, volume_map, barycentricGrad_map, map_neg, map_smul]

/-- **Uniqueness characterization of `PaperLib.Affine.Simplex.facetNormal`.** If a vector
`v ∈ vectorSpan ℝ (Set.range s.points)` is orthogonal to every edge tangent to the facet opposite
`i`, has norm `(s.faceOpposite i).volume`, and pairs positively with `s.points k₀ -ᵥ s.points i`
for some `k₀ ≠ i`, then `v = facetNormal s i`. -/
theorem facetNormal_eq_of_ortho_of_norm_of_inner_pos {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) {v : V}
    (hv_mem : v ∈ vectorSpan ℝ (Set.range s.points))
    (hv_ortho : ∀ j k : Fin (n + 1), j ≠ i → k ≠ i → ⟪v, s.points k -ᵥ s.points j⟫ = 0)
    (hv_norm : ‖v‖ = (s.faceOpposite i).volume)
    {k₀ : Fin (n + 1)} (hk₀ : k₀ ≠ i)
    (hv_pos : 0 < ⟪v, s.points k₀ -ᵥ s.points i⟫) :
    v = facetNormal s i := by
  have hfn_pos : 0 < ⟪facetNormal s i, s.points k₀ -ᵥ s.points i⟫ :=
    inner_facetNormal_edge_pos s hk₀
  let α : ℝ := ⟪v, s.points k₀ -ᵥ s.points i⟫ / ⟪facetNormal s i, s.points k₀ -ᵥ s.points i⟫
  have hα_pos : 0 < α := div_pos hv_pos hfn_pos
  let w : V := v - α • facetNormal s i
  have hw_mem : w ∈ vectorSpan ℝ (Set.range s.points) :=
    Submodule.sub_mem _ hv_mem (Submodule.smul_mem _ _ (facetNormal_mem_vectorSpan s i))
  have hw_edge (j : Fin (n + 1)) : ⟪w, s.points j -ᵥ s.points i⟫ = 0 := by
    by_cases hji : j = i
    · subst hji
      simp
    · have hdecomp :
          s.points j -ᵥ s.points i =
            (s.points j -ᵥ s.points k₀) + (s.points k₀ -ᵥ s.points i) := by
        simp
      rw [hdecomp, inner_add_right]
      have htan : ⟪w, s.points j -ᵥ s.points k₀⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, hv_ortho k₀ j hk₀ hji,
          inner_facetNormal_tangent_eq_zero s hk₀ hji, mul_zero, sub_zero]
      have hk₀_eq : ⟪w, s.points k₀ -ᵥ s.points i⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left]
        dsimp [α]
        rw [div_mul_cancel₀ _ hfn_pos.ne', sub_self]
      rw [htan, hk₀_eq, add_zero]
  have hw_orth : ∀ u ∈ vectorSpan ℝ (Set.range s.points), ⟪w, u⟫ = 0 := by
    intro u hu
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ s.points i] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      exact hw_edge j
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx
      rw [real_inner_smul_right, hx, mul_zero]
  have hv_eq : v = α • facetNormal s i :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hw_orth w hw_mem))
  have hnorm_eq : (s.faceOpposite i).volume = α * (s.faceOpposite i).volume := by
    calc
      (s.faceOpposite i).volume = ‖v‖ := hv_norm.symm
      _ = ‖α • facetNormal s i‖ := by rw [hv_eq]
      _ = α * (s.faceOpposite i).volume := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le, norm_facetNormal]
  have hα_one : α = 1 := by
    have hfv : (s.faceOpposite i).volume ≠ 0 := (s.faceOpposite i).volume_pos.ne'
    exact mul_right_cancel₀ hfv (by linarith)
  rw [hv_eq, hα_one, one_smul]

end FacetNormal

end PaperLib.Affine.Simplex

/-! ### 2. General `(m + 1)`-dimensional `m`-ary hyper-cross product -/

namespace PaperLib.Matrix

section HyperCross

variable {R : Type*} [CommRing R]

/-- The `m`-ary hyper-cross product of `m` vectors in `R^(m + 1)`, whose `i`-th coordinate is the
`(m + 1) × (m + 1)` determinant with top row `Pi.single i 1` and remaining rows `v`. -/
def hyperCross {m : ℕ} (v : Fin m → Fin (m + 1) → R) : Fin (m + 1) → R :=
  fun i ↦ _root_.Matrix.det (_root_.Matrix.vecCons (Pi.single i (1 : R)) v)

/-- Definitional unfolding of `PaperLib.Matrix.hyperCross`. -/
theorem hyperCross_def {m : ℕ} (v : Fin m → Fin (m + 1) → R) :
    hyperCross v = fun i ↦ _root_.Matrix.det (_root_.Matrix.vecCons (Pi.single i (1 : R)) v) :=
  by rfl

@[simp, grind =]
theorem hyperCross_apply {m : ℕ} (v : Fin m → Fin (m + 1) → R) (i : Fin (m + 1)) :
    hyperCross v i = _root_.Matrix.det (_root_.Matrix.vecCons (Pi.single i (1 : R)) v) := by rfl

/-- Bundled alternating `m`-linear map `(R^(m + 1))^m → R^(m + 1)` representing
`PaperLib.Matrix.hyperCross`. -/
def hyperCrossAlternating {m : ℕ} :
    AlternatingMap R (Fin (m + 1) → R) (Fin (m + 1) → R) (Fin m) :=
  AlternatingMap.pi fun i ↦ _root_.Matrix.detRowAlternating.curryLeft (Pi.single i (1 : R))

/-- Definitional unfolding of `PaperLib.Matrix.hyperCrossAlternating`. -/
theorem hyperCrossAlternating_def {m : ℕ} :
    (hyperCrossAlternating (R := R) (m := m)) =
      AlternatingMap.pi fun i ↦
        _root_.Matrix.detRowAlternating.curryLeft (Pi.single i (1 : R)) := by rfl

@[simp, grind =]
theorem hyperCrossAlternating_apply {m : ℕ} (v : Fin m → Fin (m + 1) → R) :
    hyperCrossAlternating v = hyperCross v := by rfl

/-- Signed `m × m` minor cofactor formula for the `i`-th coordinate of
`PaperLib.Matrix.hyperCross v`. -/
theorem hyperCross_eq_neg_one_pow_mul_det {m : ℕ} (v : Fin m → Fin (m + 1) → R)
    (i : Fin (m + 1)) :
    hyperCross v i =
      (-1 : R) ^ (i : ℕ) * _root_.Matrix.det (_root_.Matrix.of fun a b ↦ v a (i.succAbove b)) :=
  by
  have hdet_of (w : Fin (m + 1) → Fin (m + 1) → R) :
      _root_.Matrix.det w = _root_.Matrix.det (_root_.Matrix.of w) := rfl
  have hsub (j : Fin (m + 1)) :
      (_root_.Matrix.of (_root_.Matrix.vecCons (Pi.single i (1 : R)) v)).submatrix
          Fin.succ j.succAbove =
        _root_.Matrix.of fun a b ↦ v a (j.succAbove b) := by ext a b; simp
  rw [hyperCross_apply, hdet_of, _root_.Matrix.det_succ_row_zero]
  simp_rw [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, hsub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairing any vector `x : Fin (m + 1) → R` with `PaperLib.Matrix.hyperCross v` recovers the
determinant `_root_.Matrix.det (_root_.Matrix.vecCons x v)`. -/
theorem dotProduct_hyperCross {m : ℕ} (x : Fin (m + 1) → R) (v : Fin m → Fin (m + 1) → R) :
    x ⬝ᵥ hyperCross v = _root_.Matrix.det (_root_.Matrix.vecCons x v) := by
  have hdet_of (w : Fin (m + 1) → Fin (m + 1) → R) :
      _root_.Matrix.det w = _root_.Matrix.det (_root_.Matrix.of w) := rfl
  have hsub (j : Fin (m + 1)) :
      (_root_.Matrix.of (_root_.Matrix.vecCons x v)).submatrix Fin.succ j.succAbove =
        _root_.Matrix.of fun a b ↦ v a (j.succAbove b) := by ext a b; simp
  rw [dotProduct, hdet_of, _root_.Matrix.det_succ_row_zero]
  simp_rw [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, hsub,
    hyperCross_eq_neg_one_pow_mul_det]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetric dot-product identity
`hyperCross v ⬝ᵥ x = _root_.Matrix.det (_root_.Matrix.vecCons x v)`. -/
theorem hyperCross_dotProduct {m : ℕ} (v : Fin m → Fin (m + 1) → R) (x : Fin (m + 1) → R) :
    hyperCross v ⬝ᵥ x = _root_.Matrix.det (_root_.Matrix.vecCons x v) := by
  rw [dotProduct_comm, dotProduct_hyperCross]

/-- `PaperLib.Matrix.hyperCross v` is orthogonal to each of its `m` input vectors `v a`. -/
@[simp]
theorem dotProduct_hyperCross_self {m : ℕ} (v : Fin m → Fin (m + 1) → R) (a : Fin m) :
    v a ⬝ᵥ hyperCross v = 0 := by
  rw [dotProduct_hyperCross]
  exact _root_.Matrix.det_zero_of_row_eq
    (M := _root_.Matrix.of (_root_.Matrix.vecCons (v a) v))
    (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm (by ext k; simp)

/-- Symmetric orthogonality `hyperCross v ⬝ᵥ v a = 0` for each `a : Fin m`. -/
@[simp]
theorem hyperCross_dotProduct_self {m : ℕ} (v : Fin m → Fin (m + 1) → R) (a : Fin m) :
    hyperCross v ⬝ᵥ v a = 0 := by
  rw [dotProduct_comm, dotProduct_hyperCross_self]

/-- In ambient dimension `3` (`m = 2`), `PaperLib.Matrix.hyperCross ![u, v]` coincides with the
classical 3D cross product `crossProduct u v`. -/
@[simp]
theorem hyperCross_fin_two_eq_crossProduct (u v : Fin 3 → R) :
    hyperCross ![u, v] = crossProduct u v := by
  have hdet3 (a b c : Fin 3 → R) :
      _root_.Matrix.det ![a, b, c] = _root_.Matrix.det (_root_.Matrix.of ![a, b, c]) := rfl
  ext i
  fin_cases i <;>
  · dsimp only
    rw [hyperCross_apply, hdet3, _root_.Matrix.det_fin_three]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, _root_.Matrix.of_apply,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, cross_apply]
    ring

/-- In ambient dimension `4` (`m = 3`), `PaperLib.Matrix.hyperCross ![u, v, w]` is definitionally
equal to `Matrix.tripleCross u v w`. -/
@[simp]
theorem hyperCross_fin_three_eq_tripleCross (u v w : Fin 4 → R) :
    hyperCross ![u, v, w] = _root_.Matrix.tripleCross u v w := by rfl

end HyperCross

end PaperLib.Matrix

/-! ### 3. Edge-determinant volume, hyperplane normals, and the facet-normal bridge -/

namespace PaperLib.Affine.Simplex

open _root_.Affine (Simplex)
open _root_.Affine.Simplex

section HyperplaneNormal

/-- **Edge-determinant simplex volume formula.** For any `d`-simplex `s` in
`EuclideanSpace ℝ (Fin d)`, its volume equals the absolute determinant of the `d × d` edge matrix
`s.points i.succ - s.points 0` divided by `d!`. -/
theorem volume_eq_abs_det_div_factorial {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.volume =
      |_root_.Matrix.det
          (_root_.Matrix.of fun (i j : Fin d) ↦ (s.points i.succ - s.points 0).ofLp j)| /
        (d.factorial : ℝ) := by
  let A : _root_.Matrix (Fin d) (Fin d) ℝ :=
    _root_.Matrix.of fun (i j : Fin d) ↦ (s.points i.succ - s.points 0).ofLp j
  have hgram :
      A * Aᵀ = _root_.Matrix.gram ℝ (fun i : Fin d ↦ s.points i.succ -ᵥ s.points 0) := by
    ext i j
    simp only [A, _root_.Matrix.mul_apply, _root_.Matrix.of_apply, _root_.Matrix.transpose_apply,
      _root_.Matrix.gram_apply, vsub_eq_sub, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsq : A.det ^ 2 = ((d.factorial : ℝ) * s.volume) ^ 2 := by
    calc
      A.det ^ 2 = A.det * Aᵀ.det := by rw [sq, _root_.Matrix.det_transpose]
      _ = (A * Aᵀ).det := (_root_.Matrix.det_mul A Aᵀ).symm
      _ = ((d.factorial : ℝ) * s.volume) ^ 2 := by
        rw [hgram, s.det_gram_eq_factorial_mul_volume_sq]
  have habs : |A.det| = (d.factorial : ℝ) * s.volume := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by positivity)]
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [habs, mul_comm, mul_div_cancel_right₀ _ hfac]

/-- Unoriented `(m!)⁻¹`-scaled `PaperLib.Matrix.hyperCross` normal vector to a codimension-one
`m`-simplex `S` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def unorientedHyperplaneNormal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ((m.factorial : ℝ)⁻¹) •
    WithLp.toLp 2
      (PaperLib.Matrix.hyperCross fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp)

/-- Definitional unfolding of `PaperLib.Affine.Simplex.unorientedHyperplaneNormal`. -/
theorem unorientedHyperplaneNormal_def {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) :
    unorientedHyperplaneNormal S =
      ((m.factorial : ℝ)⁻¹) •
        WithLp.toLp 2
          (PaperLib.Matrix.hyperCross fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp) :=
  by rfl

/-- Oriented hyperplane normal vector to a codimension-one `m`-simplex `S` in
`EuclideanSpace ℝ (Fin (m + 1))`, chosen so that its inner product with reference vector `e` is
nonnegative. -/
noncomputable def hyperplaneNormal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if 0 ≤ ⟪e, unorientedHyperplaneNormal S⟫ then unorientedHyperplaneNormal S
  else -unorientedHyperplaneNormal S

/-- Definitional unfolding of `PaperLib.Affine.Simplex.hyperplaneNormal`. -/
theorem hyperplaneNormal_def {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    hyperplaneNormal S e =
      if 0 ≤ ⟪e, unorientedHyperplaneNormal S⟫ then unorientedHyperplaneNormal S
      else -unorientedHyperplaneNormal S := by rfl

/-- Pairing `unorientedHyperplaneNormal S` with `x` equals the `(m + 1) × (m + 1)` determinant
with top row `x` and edge rows `S.points a.succ - S.points 0`, divided by `m!`. -/
theorem inner_unorientedHyperplaneNormal_eq_det_div_factorial {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪unorientedHyperplaneNormal S, x⟫ =
      _root_.Matrix.det
          (_root_.Matrix.vecCons x.ofLp (fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp)) /
        (m.factorial : ℝ) := by
  rw [unorientedHyperplaneNormal_def, real_inner_smul_left]
  have hdot :
      ⟪WithLp.toLp 2
          (PaperLib.Matrix.hyperCross fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp),
          x⟫ =
        _root_.Matrix.det
          (_root_.Matrix.vecCons x.ofLp
            (fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp)) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    exact PaperLib.Matrix.dotProduct_hyperCross x.ofLp
      (fun a ↦ (S.points a.succ - S.points 0).ofLp)
  rw [hdot, inv_mul_eq_div]

/-- `unorientedHyperplaneNormal S` is orthogonal to every edge difference `S.points k - S.points j`
of `S`. -/
theorem inner_unorientedHyperplaneNormal_sub_eq_zero {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) (j k : Fin (m + 1)) :
    ⟪unorientedHyperplaneNormal S, S.points k - S.points j⟫ = 0 := by
  have hzero (l : Fin (m + 1)) :
      ⟪unorientedHyperplaneNormal S, S.points l - S.points 0⟫ = 0 := by
    refine Fin.cases (by simp) (fun a ↦ ?_) l
    rw [inner_unorientedHyperplaneNormal_eq_det_div_factorial,
      ← PaperLib.Matrix.dotProduct_hyperCross,
      PaperLib.Matrix.dotProduct_hyperCross_self
        (fun b : Fin m ↦ (S.points b.succ - S.points 0).ofLp) a,
      zero_div]
  have hsub : S.points k - S.points j = (S.points k - S.points 0) - (S.points j - S.points 0) := by
    abel
  rw [hsub, inner_sub_right, hzero k, hzero j, sub_zero]

/-- `hyperplaneNormal S e` is orthogonal to every edge difference `S.points k - S.points j` of
`S`. -/
theorem inner_hyperplaneNormal_sub_eq_zero {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) (j k : Fin (m + 1)) :
    ⟪hyperplaneNormal S e, S.points k - S.points j⟫ = 0 := by
  rw [hyperplaneNormal_def]; split_ifs
  · exact inner_unorientedHyperplaneNormal_sub_eq_zero S j k
  · rw [inner_neg_left, inner_unorientedHyperplaneNormal_sub_eq_zero S j k, neg_zero]

/-- `unorientedHyperplaneNormal S` belongs to the orthogonal complement of the direction subspace
of `S`. -/
theorem unorientedHyperplaneNormal_mem_orthogonal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) :
    unorientedHyperplaneNormal S ∈ (affineSpan ℝ (Set.range S.points)).directionᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw
  rw [direction_affineSpan, ← S.span_edgeVecs_eq_vectorSpan] at hw
  refine Submodule.span_induction ?_ (inner_zero_left _) ?_ ?_ hw
  · rintro _ ⟨a, rfl⟩; dsimp only; rw [vsub_eq_sub, real_inner_comm]
    exact inner_unorientedHyperplaneNormal_sub_eq_zero S 0 a.succ
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [real_inner_smul_left, hx, mul_zero]

/-- `hyperplaneNormal S e` belongs to the orthogonal complement of the direction subspace of
`S`. -/
theorem hyperplaneNormal_mem_orthogonal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    hyperplaneNormal S e ∈ (affineSpan ℝ (Set.range S.points)).directionᗮ := by
  rw [hyperplaneNormal_def]
  split_ifs
  · exact unorientedHyperplaneNormal_mem_orthogonal S
  · exact Submodule.neg_mem _ (unorientedHyperplaneNormal_mem_orthogonal S)

private lemma linearIndependent_finCases_of_notMem {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    {e : EuclideanSpace ℝ (Fin (m + 1))} (he : e ∉ vectorSpan ℝ (Set.range S.points)) :
    LinearIndependent ℝ
      (Fin.cases e (fun a : Fin m ↦ S.points a.succ - S.points 0)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cases_zero, Fin.cases_succ] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have he_eq : e = ∑ a : Fin m, (-(c 0)⁻¹ * c a.succ) • (S.points a.succ - S.points 0) := by
      have h1 : c 0 • e = -∑ a : Fin m, c a.succ • (S.points a.succ - S.points 0) :=
        eq_neg_of_add_eq_zero_left hc
      calc
        e = (c 0)⁻¹ • (c 0 • e) := by rw [inv_smul_smul₀ h0]
        _ = (c 0)⁻¹ • (-∑ a : Fin m, c a.succ • (S.points a.succ - S.points 0)) := by rw [h1]
        _ = ∑ a : Fin m, (-(c 0)⁻¹ * c a.succ) • (S.points a.succ - S.points 0) := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_smul, ← neg_smul, neg_mul]
    apply he
    rw [← S.span_edgeVecs_eq_vectorSpan, he_eq]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [hc0, zero_smul, zero_add] at hc
  have hli := Fintype.linearIndependent_iff.mp S.linearIndependent_points_succ_sub_zero
    (fun a ↦ c a.succ) hc
  intro i
  refine Fin.cases hc0 hli i

private lemma inner_unorientedHyperplaneNormal_ne_zero_of_notMem {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    {e : EuclideanSpace ℝ (Fin (m + 1))} (he : e ∉ vectorSpan ℝ (Set.range S.points)) :
    ⟪unorientedHyperplaneNormal S, e⟫ ≠ 0 := by
  let w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cases e (fun a : Fin m ↦ S.points a.succ - S.points 0)
  let M : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    _root_.Matrix.vecCons e.ofLp (fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp)
  have hgram : M * Mᵀ = _root_.Matrix.gram ℝ w := by
    ext i j
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, _root_.Matrix.gram_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi : M i k = (w i).ofLp k := by cases i using Fin.cases <;> rfl
    have hj : M j k = (w j).ofLp k := by cases j using Fin.cases <;> rfl
    rw [hi, hj, mul_comm]
  have hpos : 0 < (_root_.Matrix.gram ℝ w).det :=
    (_root_.Matrix.posDef_gram_of_linearIndependent
      (linearIndependent_finCases_of_notMem S he)).det_pos
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    rw [← hgram, _root_.Matrix.det_mul, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  rw [inner_unorientedHyperplaneNormal_eq_det_div_factorial]
  exact div_ne_zero hdet_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- For any codimension-one simplex `S` in `EuclideanSpace ℝ (Fin (m + 1))`,
`unorientedHyperplaneNormal S` is nonzero. -/
theorem unorientedHyperplaneNormal_ne_zero {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) :
    unorientedHyperplaneNormal S ≠ 0 := by
  have hne_top : vectorSpan ℝ (Set.range S.points) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (vectorSpan ℝ (Set.range S.points)) = m := by
      simpa using S.independent.finrank_vectorSpan (Fintype.card_fin (m + 1))
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e, e ∉ vectorSpan ℝ (Set.range S.points) := by
    by_contra h
    push Not at h
    exact hne_top (Submodule.eq_top_iff'.mpr h)
  intro h0
  exact inner_unorientedHyperplaneNormal_ne_zero_of_notMem S he (by rw [h0, inner_zero_left])

/-- **Hyper-cross volume-norm identity.** For any codimension-one `m`-simplex `S` in
`EuclideanSpace ℝ (Fin (m + 1))`, `‖unorientedHyperplaneNormal S‖ = S.volume`. -/
@[simp]
theorem norm_unorientedHyperplaneNormal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m) :
    ‖unorientedHyperplaneNormal S‖ = S.volume := by
  let u : EuclideanSpace ℝ (Fin (m + 1)) := unorientedHyperplaneNormal S
  have hu_ne : u ≠ 0 := unorientedHyperplaneNormal_ne_zero S
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let unit_u : EuclideanSpace ℝ (Fin (m + 1)) := ‖u‖⁻¹ • u
  have hunit_norm : ‖unit_u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm_pos.le),
      inv_mul_cancel₀ hu_norm_pos.ne']
  have hunit_notMem : unit_u ∉ vectorSpan ℝ (Set.range S.points) := by
    intro hmem
    have horth := unorientedHyperplaneNormal_mem_orthogonal S
    rw [Submodule.mem_orthogonal] at horth
    have h0 : ⟪unit_u, u⟫ = 0 := by
      rw [← direction_affineSpan] at hmem
      exact horth unit_u hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ hu_norm_pos.ne'] at h0
    exact hu_norm_pos.ne' h0
  let q : EuclideanSpace ℝ (Fin (m + 1)) := S.points 0 + unit_u
  let pts : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cases (S.points 0) (Fin.cases q (fun a : Fin m ↦ S.points a.succ))
  have hpts_edge :
      (fun i : Fin (m + 1) ↦ pts i.succ - pts 0) =
        Fin.cases unit_u (fun a : Fin m ↦ S.points a.succ - S.points 0) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change q - S.points 0 = unit_u
      simp [q]
    | succ a =>
      rfl
  have hli : LinearIndependent ℝ (fun i : Fin (m + 1) ↦ pts i.succ - pts 0) := by
    rw [hpts_edge]
    exact linearIndependent_finCases_of_notMem S hunit_notMem
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    ofLinearIndependentSubZero pts hli
  have hT_face : T.faceOpposite 1 = S := by
    ext k
    rw [_root_.Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    simp only [Fin.cast_refl, id_eq]
    cases k using Fin.cases with
    | zero =>
      have h10 : (1 : Fin (m + 2)).succAbove 0 = 0 := rfl
      rw [h10]
      rfl
    | succ a =>
      have h1s : (1 : Fin (m + 2)).succAbove a.succ = a.succ.succ :=
        Fin.succAbove_of_le_castSucc 1 a.succ (by simp [Fin.le_def])
      rw [h1s]
      rfl
  have hT_foot : T.altitudeFoot 1 = S.points 0 := by
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
      affineSpan ℝ (Set.range (T.faceOpposite 1).points)
    have hA : A = affineSpan ℝ (Set.range S.points) := by
      dsimp only [A]
      rw [hT_face]
    have hmem_dir : T.altitudeFoot 1 -ᵥ S.points 0 ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (T.altitudeFoot_mem_affineSpan_faceOpposite 1)
        (by rw [hA]; exact subset_affineSpan ℝ _ ⟨0, rfl⟩)
    have hmem_orth : T.altitudeFoot 1 -ᵥ S.points 0 ∈ A.directionᗮ := by
      have hdecomp :
          T.altitudeFoot 1 -ᵥ S.points 0 =
            (T.altitudeFoot 1 -ᵥ T.points 1) + (T.points 1 -ᵥ S.points 0) := by
        simp
      rw [hdecomp]
      refine Submodule.add_mem _
        (EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal A (T.points 1)) ?_
      have hp10 : T.points 1 -ᵥ S.points 0 = unit_u := by
        change q - S.points 0 = unit_u
        simp [q]
      rw [hp10, hA]
      exact Submodule.smul_mem _ _ (unorientedHyperplaneNormal_mem_orthogonal S)
    have hself : ⟪T.altitudeFoot 1 -ᵥ S.points 0, T.altitudeFoot 1 -ᵥ S.points 0⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hmem_dir hmem_orth
    exact vsub_eq_zero_iff_eq.mp (inner_self_eq_zero.mp hself)
  have hT_height : T.height 1 = 1 := by
    rw [_root_.Affine.Simplex.height, hT_foot, dist_eq_norm_vsub]
    have hp10 : T.points 1 -ᵥ S.points 0 = unit_u := by
      change q - S.points 0 = unit_u
      simp [q]
    rw [hp10, hunit_norm]
  have hT_vol1 : T.volume = ((m + 1 : ℕ) : ℝ)⁻¹ * S.volume := by
    rw [T.volume_eq 1, hT_height, hT_face, mul_one]
  have hmat_eq :
      (_root_.Matrix.of fun (i j : Fin (m + 1)) ↦ (T.points i.succ - T.points 0).ofLp j) =
        _root_.Matrix.vecCons unit_u.ofLp
          (fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      change (q - S.points 0).ofLp j = unit_u.ofLp j
      simp [q]
    | succ a =>
      rfl
  have hdet :
      _root_.Matrix.det (_root_.Matrix.vecCons unit_u.ofLp
        (fun a : Fin m ↦ (S.points a.succ - S.points 0).ofLp)) =
          (m.factorial : ℝ) * ‖u‖ := by
    have hin := inner_unorientedHyperplaneNormal_eq_det_div_factorial S unit_u
    have hin_lhs : ⟪unorientedHyperplaneNormal S, unit_u⟫ = ‖u‖ := by
      change ⟪u, ‖u‖⁻¹ • u⟫ = ‖u‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hu_norm_pos.ne']
    rw [hin_lhs] at hin
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    linarith [(eq_div_iff hfac).mp hin]
  have hT_vol2 : T.volume = ‖u‖ / ((m + 1 : ℕ) : ℝ) := by
    rw [volume_eq_abs_det_div_factorial T, hmat_eq, hdet, abs_of_nonneg (by positivity),
      Nat.factorial_succ, Nat.cast_mul]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  have heq : ((m + 1 : ℕ) : ℝ)⁻¹ * S.volume = ‖u‖ / ((m + 1 : ℕ) : ℝ) :=
    hT_vol1.symm.trans hT_vol2
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [inv_mul_eq_div] at heq
  exact ((div_left_inj₀ hm1).mp heq).symm

/-- The norm of the oriented hyperplane normal `hyperplaneNormal S e` equals `S.volume` for every
reference vector `e`. -/
@[simp]
theorem norm_hyperplaneNormal {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖hyperplaneNormal S e‖ = S.volume := by
  rw [hyperplaneNormal_def]
  split_ifs <;> simp [norm_unorientedHyperplaneNormal]

/-- For every reference vector `e`, `hyperplaneNormal S e` is nonzero. -/
theorem hyperplaneNormal_ne_zero {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    hyperplaneNormal S e ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_hyperplaneNormal]
  exact S.volume_pos.ne'

/-- When `e ∉ vectorSpan ℝ (Set.range S.points)`, the oriented hyperplane normal
`hyperplaneNormal S e` pairs strictly positively with `e`. -/
theorem inner_hyperplaneNormal_pos_of_notMem {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) m)
    {e : EuclideanSpace ℝ (Fin (m + 1))} (he : e ∉ vectorSpan ℝ (Set.range S.points)) :
    0 < ⟪hyperplaneNormal S e, e⟫ := by
  have hne : ⟪e, unorientedHyperplaneNormal S⟫ ≠ 0 := by
    rw [real_inner_comm]
    exact inner_unorientedHyperplaneNormal_ne_zero_of_notMem S he
  rw [hyperplaneNormal_def]
  split_ifs with hnonneg
  · rw [real_inner_comm]
    exact lt_of_le_of_ne hnonneg hne.symm
  · rw [inner_neg_left, real_inner_comm]
    exact neg_pos.mpr (not_le.mp hnonneg)

/-- **Hyper-cross facet-normal bridge theorem.** For any `(m + 1)`-simplex `T` in
`EuclideanSpace ℝ (Fin (m + 1))` and any vertices `k ≠ i`, the oriented hyperplane normal of
`T.faceOpposite i` with outward reference vector `T.points k - T.points i` coincides with
`facetNormal T i`. -/
theorem faceOpposite_hyperplaneNormal_eq_facetNormal {m : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {i k : Fin (m + 2)} (hk : k ≠ i) :
    hyperplaneNormal (T.faceOpposite i) (T.points k - T.points i) = facetNormal T i := by
  have hspan_top : vectorSpan ℝ (Set.range T.points) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    simpa using T.independent.finrank_vectorSpan (Fintype.card_fin (m + 2))
  have hnotMem :
      T.points k - T.points i ∉ vectorSpan ℝ (Set.range (T.faceOpposite i).points) := by
    intro hmem
    rw [← direction_affineSpan] at hmem
    have hneg : T.points i -ᵥ T.points k ∈
        (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction := by
      have heq : T.points i -ᵥ T.points k = -(T.points k - T.points i) := by
        rw [vsub_eq_sub]
        abel
      rw [heq]
      exact Submodule.neg_mem _ hmem
    have hk_mem : T.points k ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) :=
      T.points_mem_affineSpan_faceOpposite.mpr hk
    have hi_mem : T.points i ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
      have hvadd := AffineSubspace.vadd_mem_of_mem_direction hneg hk_mem
      rwa [vsub_vadd] at hvadd
    exact (T.points_mem_affineSpan_faceOpposite.mp hi_mem) rfl
  refine facetNormal_eq_of_ortho_of_norm_of_inner_pos T i
    (by rw [hspan_top]; exact Submodule.mem_top) ?_
    (norm_hyperplaneNormal (T.faceOpposite i) _) hk
    (by
      rw [vsub_eq_sub]
      exact inner_hyperplaneNormal_pos_of_notMem (T.faceOpposite i) hnotMem)
  intro j l hj hl
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
  have hfp (x : Fin (m + 1)) : (T.faceOpposite i).points x = T.points (i.succAbove x) := by
    simp [_root_.Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  rw [vsub_eq_sub, ← hfp l', ← hfp j']
  exact inner_hyperplaneNormal_sub_eq_zero (T.faceOpposite i) _ j' l'

end HyperplaneNormal

/-! ### 4. Canonical `stdEuclideanSimplex` volume and `4`-simplex facet-normal benchmarks -/

section StdEuclideanSimplexBenchmarks

/-- For every dimension `d : ℕ`, the canonical Euclidean `d`-simplex `stdEuclideanSimplex d` has
volume `(d!)⁻¹`. -/
@[simp]
theorem stdEuclideanSimplex_volume (d : ℕ) :
    (stdEuclideanSimplex d).volume = ((d.factorial : ℝ))⁻¹ := by
  rw [volume_eq_abs_det_div_factorial]
  have hmat :
      (_root_.Matrix.of fun (i j : Fin d) ↦
        ((stdEuclideanSimplex d).points i.succ - (stdEuclideanSimplex d).points 0).ofLp j) = 1 := by
    ext i j
    simp [stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_zero,
      _root_.Matrix.one_apply, eq_comm]
  rw [hmat, _root_.Matrix.det_one, abs_one, one_div]

/-- The canonical Euclidean `4`-simplex `stdEuclideanSimplex 4` has volume `1 / 24`. -/
theorem stdEuclideanSimplex_four_volume : (stdEuclideanSimplex 4).volume = 1 / 24 := by
  rw [stdEuclideanSimplex_volume]; norm_num [Nat.factorial]

/-- For `d ≥ 1` and `j : Fin d`, the `(j + 1)`-st barycentric gradient of `stdEuclideanSimplex d`
is the standard basis vector `EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_barycentricGrad_succ {d : ℕ} [NeZero d] (j : Fin d) :
    (stdEuclideanSimplex d).barycentricGrad j.succ = EuclideanSpace.single j (1 : ℝ) := by
  symm
  refine (stdEuclideanSimplex d).barycentricGrad_eq_of_inner_vsub j.succ ?_ ?_
  · rw [← span_edgeVecs_eq_vectorSpan]
    exact Submodule.subset_span ⟨j, by simp [stdEuclideanSimplex_points_succ]⟩
  · intro a b
    have hval (m : Fin (d + 1)) :
        ⟪EuclideanSpace.single j (1 : ℝ), (stdEuclideanSimplex d).points m⟫ =
          if m = j.succ then 1 else 0 := by
      refine Fin.cases (by simp [(Fin.succ_ne_zero j).symm]) (fun m' ↦ ?_) m
      rw [stdEuclideanSimplex_points_succ, EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp [eq_comm, Fin.succ_inj]
    rw [vsub_eq_sub, inner_sub_right, hval a, hval b]

/-- For `d ≥ 1`, the `0`-th barycentric gradient of `stdEuclideanSimplex d` is
`-∑ j : Fin d, EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_barycentricGrad_zero (d : ℕ) [NeZero d] :
    (stdEuclideanSimplex d).barycentricGrad 0 =
      -∑ j : Fin d, EuclideanSpace.single j (1 : ℝ) := by
  have hsum := (stdEuclideanSimplex d).sum_barycentricGrad
  rw [Fin.sum_univ_succ] at hsum
  simp_rw [stdEuclideanSimplex_barycentricGrad_succ] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- For `d ≥ 1` and `j : Fin d`, the outward facet normal of `stdEuclideanSimplex d` opposite
coordinate vertex `j.succ` is `-((d - 1)!)⁻¹ • EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_facetNormal_succ {d : ℕ} [NeZero d] (j : Fin d) :
    facetNormal (stdEuclideanSimplex d) j.succ =
      -(((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single j (1 : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [facetNormal_def, stdEuclideanSimplex_volume, stdEuclideanSimplex_barycentricGrad_succ]
  congr 2; rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- For `d ≥ 1`, the outward facet normal of `stdEuclideanSimplex d` opposite the origin vertex `0`
is `((d - 1)!)⁻¹ • ∑ j : Fin d, EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_facetNormal_zero (d : ℕ) [NeZero d] :
    facetNormal (stdEuclideanSimplex d) 0 =
      ((d - 1).factorial : ℝ)⁻¹ • ∑ j : Fin d, EuclideanSpace.single j (1 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [facetNormal_def, stdEuclideanSimplex_volume, stdEuclideanSimplex_barycentricGrad_zero,
    smul_neg, neg_neg]
  congr 1; rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- On `stdEuclideanSimplex 4`, the outward facet normal opposite vertex `0` is
`(1 / 6) • ∑ j : Fin 4, EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_four_facetNormal_zero :
    facetNormal (stdEuclideanSimplex 4) 0 =
      (1 / 6 : ℝ) • ∑ j : Fin 4, EuclideanSpace.single j (1 : ℝ) := by
  rw [stdEuclideanSimplex_facetNormal_zero]; norm_num [Nat.factorial]

/-- On `stdEuclideanSimplex 4`, the outward facet normal opposite coordinate vertex `j.succ` is
`-(1 / 6) • EuclideanSpace.single j 1`. -/
theorem stdEuclideanSimplex_four_facetNormal_succ (j : Fin 4) :
    facetNormal (stdEuclideanSimplex 4) j.succ =
      -((1 / 6 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
  rw [stdEuclideanSimplex_facetNormal_succ]; norm_num [Nat.factorial]

/-- On `stdEuclideanSimplex 4`, the outward facet normal opposite vertex `0` has Euclidean norm
`1 / 3`. -/
theorem norm_stdEuclideanSimplex_four_facetNormal_zero :
    ‖facetNormal (stdEuclideanSimplex 4) 0‖ = 1 / 3 := by
  rw [stdEuclideanSimplex_four_facetNormal_zero, norm_smul, Real.norm_of_nonneg (by norm_num),
    EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 4, ‖(∑ j : Fin 4, EuclideanSpace.single j (1 : ℝ)) i‖ ^ 2) = 4 := by
    have hcoord (i : Fin 4) : (∑ j : Fin 4, EuclideanSpace.single j (1 : ℝ)) i = 1 := by simp
    simp [hcoord]
  rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- On `stdEuclideanSimplex 4`, the outward facet normal opposite each coordinate vertex `j.succ`
has Euclidean norm `1 / 6`. -/
theorem norm_stdEuclideanSimplex_four_facetNormal_succ (j : Fin 4) :
    ‖facetNormal (stdEuclideanSimplex 4) j.succ‖ = 1 / 6 := by
  rw [stdEuclideanSimplex_four_facetNormal_succ, norm_neg, norm_smul,
    Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 4, ‖(EuclideanSpace.single j (1 : ℝ)) i‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, Real.sqrt_one, mul_one]

/-- The `3`-dimensional hypotenuse facet `(stdEuclideanSimplex 4).faceOpposite 0` has volume
`1 / 3`. -/
theorem stdEuclideanSimplex_four_faceOpposite_zero_volume :
    ((stdEuclideanSimplex 4).faceOpposite 0).volume = 1 / 3 := by
  rw [← norm_facetNormal, norm_stdEuclideanSimplex_four_facetNormal_zero]

/-- Each `3`-dimensional coordinate facet `(stdEuclideanSimplex 4).faceOpposite j.succ` of
`stdEuclideanSimplex 4` has volume `1 / 6`. -/
theorem stdEuclideanSimplex_four_faceOpposite_succ_volume (j : Fin 4) :
    ((stdEuclideanSimplex 4).faceOpposite j.succ).volume = 1 / 6 := by
  rw [← norm_facetNormal, norm_stdEuclideanSimplex_four_facetNormal_succ]

/-- Direct ternary hyper-cross evaluation on the hypotenuse `3`-facet
`(stdEuclideanSimplex 4).faceOpposite 0` of `stdEuclideanSimplex 4`. -/
theorem stdEuclideanSimplex_four_faceOpposite_zero_unorientedHyperplaneNormal :
    unorientedHyperplaneNormal ((stdEuclideanSimplex 4).faceOpposite 0) =
      (1 / 6 : ℝ) • ∑ j : Fin 4, EuclideanSpace.single j (1 : ℝ) := by
  have hfp (x : Fin 4) : ((stdEuclideanSimplex 4).faceOpposite 0).points x =
      EuclideanSpace.single x (1 : ℝ) := by
    simp [faceOpposite_point_eq_point_succAbove, stdEuclideanSimplex_points_succ]
  ext i; rw [unorientedHyperplaneNormal_def]
  have hsum : (∑ j : Fin 4, EuclideanSpace.single j (1 : ℝ)) i = 1 := by simp
  simp only [PiLp.smul_apply, smul_eq_mul, hsum, mul_one]
  change ((Nat.factorial 3 : ℝ))⁻¹ * PaperLib.Matrix.hyperCross _ i = 1 / 6
  rw [PaperLib.Matrix.hyperCross_eq_neg_one_pow_mul_det, _root_.Matrix.det_fin_three]
  simp_rw [_root_.Matrix.of_apply, hfp]
  fin_cases i <;>
    norm_num [Nat.factorial, PiLp.sub_apply, PiLp.single_apply, Fin.succAbove, Fin.lt_def]

/-- Orienting the hyperplane normal of `(stdEuclideanSimplex 4).faceOpposite 0` against
`EuclideanSpace.single 0 1 - 0` recovers `facetNormal (stdEuclideanSimplex 4) 0`. -/
theorem stdEuclideanSimplex_four_faceOpposite_zero_hyperplaneNormal :
    hyperplaneNormal ((stdEuclideanSimplex 4).faceOpposite 0)
        (EuclideanSpace.single 0 (1 : ℝ) - 0) =
      facetNormal (stdEuclideanSimplex 4) 0 := by
  have h := faceOpposite_hyperplaneNormal_eq_facetNormal (stdEuclideanSimplex 4)
    (i := 0) (k := (0 : Fin 4).succ) (Fin.succ_ne_zero 0)
  rwa [stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_zero] at h

/-- Direct ternary hyper-cross evaluation on each coordinate `3`-facet
`(stdEuclideanSimplex 4).faceOpposite j.succ` of `stdEuclideanSimplex 4`. -/
theorem stdEuclideanSimplex_four_faceOpposite_succ_unorientedHyperplaneNormal (j : Fin 4) :
    unorientedHyperplaneNormal ((stdEuclideanSimplex 4).faceOpposite j.succ) =
      ((-1 : ℝ) ^ (j : ℕ) * (1 / 6 : ℝ)) • EuclideanSpace.single j (1 : ℝ) := by
  have hp0 : ((stdEuclideanSimplex 4).faceOpposite j.succ).points 0 = 0 := by
    simp [faceOpposite_point_eq_point_succAbove, stdEuclideanSimplex_points_zero]
  have hps (a : Fin 3) : ((stdEuclideanSimplex 4).faceOpposite j.succ).points a.succ =
      EuclideanSpace.single (j.succAbove a) (1 : ℝ) := by
    simp [faceOpposite_point_eq_point_succAbove, Fin.succ_succAbove_succ,
      stdEuclideanSimplex_points_succ]
  ext i; rw [unorientedHyperplaneNormal_def]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [PaperLib.Matrix.hyperCross_eq_neg_one_pow_mul_det]; simp_rw [hps, hp0, sub_zero]
  have hfac : ((Nat.factorial 3 : ℝ))⁻¹ = 1 / 6 := by norm_num [Nat.factorial]
  by_cases hij : i = j
  · subst hij
    have hone : (_root_.Matrix.of fun a b : Fin 3 ↦
        (EuclideanSpace.single (i.succAbove a) (1 : ℝ)).ofLp (i.succAbove b)) = 1 := by
      ext a b; simp [PiLp.single_apply, _root_.Matrix.one_apply, eq_comm]
    rw [hone, _root_.Matrix.det_one, hfac]; simp [mul_comm]
  · obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq hij
    rw [_root_.Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ by
      simp [_root_.Matrix.of_apply, ha₀, PiLp.single_apply]]
    simp [hij]

/-- Orienting the hyperplane normal of `(stdEuclideanSimplex 4).faceOpposite j.succ` against
`0 - EuclideanSpace.single j 1` recovers `facetNormal (stdEuclideanSimplex 4) j.succ`. -/
theorem stdEuclideanSimplex_four_faceOpposite_succ_hyperplaneNormal (j : Fin 4) :
    hyperplaneNormal ((stdEuclideanSimplex 4).faceOpposite j.succ)
        (0 - EuclideanSpace.single j (1 : ℝ)) =
      facetNormal (stdEuclideanSimplex 4) j.succ := by
  have h := faceOpposite_hyperplaneNormal_eq_facetNormal (stdEuclideanSimplex 4)
    (i := j.succ) (k := 0) (Fin.succ_ne_zero j).symm
  rwa [stdEuclideanSimplex_points_zero, stdEuclideanSimplex_points_succ] at h

end StdEuclideanSimplexBenchmarks

end PaperLib.Affine.Simplex
