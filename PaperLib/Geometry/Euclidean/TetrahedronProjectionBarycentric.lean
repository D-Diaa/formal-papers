module

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.SimplexBarycentric
public import PaperLib.Geometry.Euclidean.SimplexVolume
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.SimplexIncenter
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Face Projections and Barycentric Coordinates for Triangles and Tetrahedra

This module develops closed-form barycentric coordinate formulas and matrix transition identities
for orthogonal projections onto affine planes of triangles and faces of Euclidean simplices:

* **Triangle orthogonal projection in barycentric coordinates**: For any nondegenerate triangle
  $T = (P_0, P_1, P_2)$ in a real Euclidean affine space and any ambient point $p$, the orthogonal
  projection $H = \pi_T(p)$ onto $\mathrm{aff}(P_0, P_1, P_2)$ has barycentric coordinates
  determined uniquely by a $3 \times 3$ linear system `Affine.Triangle.projSystemMatrix` whose
  determinant equals $16\,\mathrm{area}(T)^2$, yielding the explicit Heron-type closed-form
  formulas in terms of squared edge lengths, $\Delta_2 = \frac{1}{2}(d_{01}^2 + d_{12}^2 +
  d_{20}^2)$, and squared vertex-to-point distance differences.
* **Simplex face barycentric embedding and affine transition**: Embedding barycentric coordinates
  from an opposite face `S.faceOpposite i` into an $n$-simplex `S` (`S.barycentricCoord q i = 0`
  and `S.barycentricCoord q (i.succAbove m) = (S.faceOpposite i).barycentricCoord q m`), together
  with the affine transition law expressing the face-projection barycentric coordinates of any
  point $P_0 \in \mathrm{aff}(S)$ linearly in terms of the barycentric coordinates of $P_0$ and
  those of the opposite-vertex altitude foot (both componentwise and in $3 \times 4$ and
  $4 \times 4$ matrix forms).
* **Special centers and their face projections**: Exact barycentric coordinates of the simplex
  centroid (`1 / (n + 1)`) and incenter (`vol(F_j) / ∑_k vol(F_k)`), and explicit face-projection
  barycentric coordinate formulas for the circumcenter, centroid, and incenter of a tetrahedron.
* **Non-degenerate Euclidean witnesses**: Concrete evaluations on the regular tetrahedron and the
  orthogonal corner tetrahedron in $\mathbb{R}^3$.

All results hold under standard Lean axioms.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace
open PaperLib.Affine.Simplex

namespace Affine.Triangle

section TriangleOrthProj

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Half-sum of the squared edge lengths of a Euclidean triangle:
$\Delta_2(T) = \frac{1}{2}(d(P_0, P_1)^2 + d(P_1, P_2)^2 + d(P_2, P_0)^2)$. -/
noncomputable def edgeSqHalfSum (T : Triangle ℝ P) : ℝ :=
  (1 / 2 : ℝ) * (dist (T.points 0) (T.points 1) ^ 2 +
    dist (T.points 1) (T.points 2) ^ 2 + dist (T.points 2) (T.points 0) ^ 2)

/-- Definitional unfolding of `Affine.Triangle.edgeSqHalfSum`. -/
theorem edgeSqHalfSum_def (T : Triangle ℝ P) :
    T.edgeSqHalfSum = (1 / 2 : ℝ) * (dist (T.points 0) (T.points 1) ^ 2 +
      dist (T.points 1) (T.points 2) ^ 2 + dist (T.points 2) (T.points 0) ^ 2) := by
  rfl

/-- Orthogonal projection point of `p` onto the affine plane of the triangle `T`. -/
noncomputable def orthProjPoint (T : Triangle ℝ P) (p : P) : P :=
  (EuclideanGeometry.triangleOrthProj (T.points 0) (T.points 1) (T.points 2) p : P)

/-- Function-level unfolding of `Affine.Triangle.orthProjPoint`. -/
theorem orthProjPoint_def (T : Triangle ℝ P) :
    T.orthProjPoint = fun p ↦
      (EuclideanGeometry.triangleOrthProj (T.points 0) (T.points 1) (T.points 2) p : P) := by
  rfl

/-- Pointwise evaluation of `Affine.Triangle.orthProjPoint`. -/
theorem orthProjPoint_apply (T : Triangle ℝ P) (p : P) :
    T.orthProjPoint p =
      (EuclideanGeometry.triangleOrthProj (T.points 0) (T.points 1) (T.points 2) p : P) := by
  rfl

private lemma range_triangle_points_eq_vec3 (T : Triangle ℝ P) :
    Set.range ![T.points 0, T.points 1, T.points 2] = Set.range T.points := by
  have hfn : ![T.points 0, T.points 1, T.points 2] = T.points := by
    ext k
    fin_cases k <;> rfl
  rw [hfn]

/-- The orthogonal projection `T.orthProjPoint p` lies in `affineSpan ℝ (Set.range T.points)`. -/
theorem orthProjPoint_mem_affineSpan (T : Triangle ℝ P) (p : P) :
    T.orthProjPoint p ∈ affineSpan ℝ (Set.range T.points) := by
  rw [orthProjPoint_apply, ← range_triangle_points_eq_vec3 T]
  exact (EuclideanGeometry.triangleOrthProj (T.points 0) (T.points 1) (T.points 2) p).property

/-- The residual `p -ᵥ T.orthProjPoint p` is orthogonal to the direction of `T`. -/
theorem vsub_orthProjPoint_mem_orthogonal (T : Triangle ℝ P) (p : P) :
    p -ᵥ T.orthProjPoint p ∈ (affineSpan ℝ (Set.range T.points)).directionᗮ := by
  rw [orthProjPoint_apply, ← range_triangle_points_eq_vec3 T]
  exact EuclideanGeometry.vsub_triangleOrthProj_mem_orthogonal _ _ _ p

/-- Any point already in the affine plane of `T` is fixed by `T.orthProjPoint`. -/
theorem orthProjPoint_of_mem_affineSpan (T : Triangle ℝ P) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range T.points)) :
    T.orthProjPoint p = p := by
  rw [orthProjPoint_apply]
  have hp' : p ∈ affineSpan ℝ (Set.range ![T.points 0, T.points 1, T.points 2]) := by
    rwa [range_triangle_points_eq_vec3 T]
  rw [EuclideanGeometry.triangleOrthProj_of_mem_affineSpan _ _ _ hp']

/-- Every vertex of `T` is fixed by `T.orthProjPoint`. -/
@[simp]
theorem orthProjPoint_vertex (T : Triangle ℝ P) (i : Fin 3) :
    T.orthProjPoint (T.points i) = T.points i :=
  T.orthProjPoint_of_mem_affineSpan (subset_affineSpan ℝ _ ⟨i, rfl⟩)

/-- `T.orthProjPoint p` coincides with the Mathlib orthogonal projection onto the affine span
of `T`. -/
theorem orthProjPoint_eq_orthogonalProjectionSpan (T : Triangle ℝ P) (p : P) :
    T.orthProjPoint p = (T.orthogonalProjectionSpan p : P) := by
  have h1 := T.orthProjPoint_mem_affineSpan p
  have h2 := (T.orthogonalProjectionSpan p).property
  have hdir : T.orthProjPoint p -ᵥ (T.orthogonalProjectionSpan p : P) ∈
      (affineSpan ℝ (Set.range T.points)).direction :=
    AffineSubspace.vsub_mem_direction h1 h2
  have horth1 : p -ᵥ T.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ :=
    T.vsub_orthProjPoint_mem_orthogonal p
  have horth2 : p -ᵥ (T.orthogonalProjectionSpan p : P) ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ :=
    EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ p
  have horth : T.orthProjPoint p -ᵥ (T.orthogonalProjectionSpan p : P) ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ := by
    have heq : T.orthProjPoint p -ᵥ (T.orthogonalProjectionSpan p : P) =
        (p -ᵥ (T.orthogonalProjectionSpan p : P)) - (p -ᵥ T.orthProjPoint p) := by
      rw [vsub_sub_vsub_cancel_left]
    rw [heq]
    exact Submodule.sub_mem _ horth2 horth1
  have hinner : ⟪T.orthProjPoint p -ᵥ (T.orthogonalProjectionSpan p : P),
      T.orthProjPoint p -ᵥ (T.orthogonalProjectionSpan p : P)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hdir horth
  exact vsub_eq_zero_iff_eq.mp (inner_self_eq_zero.mp hinner)

/-- Orthogonal projection onto a triangle is invariant under vertex reindexing. -/
theorem orthProjPoint_reindex (T : Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (p : P) :
    orthProjPoint (T.reindex e) p = T.orthProjPoint p := by
  let T' : Triangle ℝ P := T.reindex e
  have hspan : affineSpan ℝ (Set.range T'.points) =
      affineSpan ℝ (Set.range T.points) := by
    congr 1
    ext x
    simp only [T', Set.mem_range, Simplex.reindex_points, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e j, by simp [hj]⟩⟩
  have h1 : T'.orthProjPoint p ∈ affineSpan ℝ (Set.range T.points) :=
    hspan ▸ T'.orthProjPoint_mem_affineSpan p
  have h2 := T.orthProjPoint_mem_affineSpan p
  have hdir : T'.orthProjPoint p -ᵥ T.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).direction :=
    AffineSubspace.vsub_mem_direction h1 h2
  have horth1 : p -ᵥ T'.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ :=
    hspan ▸ T'.vsub_orthProjPoint_mem_orthogonal p
  have horth2 := T.vsub_orthProjPoint_mem_orthogonal p
  have horth : T'.orthProjPoint p -ᵥ T.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ := by
    have heq : T'.orthProjPoint p -ᵥ T.orthProjPoint p =
        (p -ᵥ T.orthProjPoint p) - (p -ᵥ T'.orthProjPoint p) := by
      rw [vsub_sub_vsub_cancel_left]
    rw [heq]
    exact Submodule.sub_mem _ horth2 horth1
  exact vsub_eq_zero_iff_eq.mp
    (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hdir horth))

/-- Orthogonal projection onto a triangle commutes with affine combinations. -/
theorem orthProjPoint_affineCombination (T : Triangle ℝ P) {ι : Type*} (s : Finset ι)
    (q : ι → P) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    T.orthProjPoint (s.affineCombination ℝ q w) =
      s.affineCombination ℝ (fun i ↦ T.orthProjPoint (q i)) w := by
  have hfn : T.orthProjPoint = fun p ↦
      ((affineSpan ℝ (Set.range T.points)).subtype.comp
        T.orthogonalProjectionSpan) p := by
    ext p
    exact T.orthProjPoint_eq_orthogonalProjectionSpan p
  rw [hfn]
  exact Finset.map_affineCombination s q w hw _

/-- Pythagorean identity relating vertex-to-point distance with vertex-to-projection distance. -/
theorem dist_vertex_sq_eq_dist_orthProjPoint_sq_add (T : Triangle ℝ P) (m : Fin 3) (p : P) :
    dist (T.points m) p ^ 2 =
      dist (T.points m) (T.orthProjPoint p) ^ 2 + dist (T.orthProjPoint p) p ^ 2 := by
  have hmem : T.points m -ᵥ T.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨m, rfl⟩)
      (T.orthProjPoint_mem_affineSpan p)
  have horth : p -ᵥ T.orthProjPoint p ∈
      (affineSpan ℝ (Set.range T.points)).directionᗮ :=
    T.vsub_orthProjPoint_mem_orthogonal p
  have hinner : ⟪T.points m -ᵥ T.orthProjPoint p, T.orthProjPoint p -ᵥ p⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev p (T.orthProjPoint p), inner_neg_right,
      Submodule.inner_right_of_mem_orthogonal hmem horth, neg_zero]
  rw [dist_eq_norm_vsub V (T.points m) p, dist_eq_norm_vsub V (T.points m) (T.orthProjPoint p),
    dist_eq_norm_vsub V (T.orthProjPoint p) p]
  have hadd : T.points m -ᵥ p =
      (T.points m -ᵥ T.orthProjPoint p) + (T.orthProjPoint p -ᵥ p) :=
    (vsub_add_vsub_cancel (T.points m) (T.orthProjPoint p) p).symm
  rw [hadd, norm_add_sq_real, hinner]
  ring

/-- Difference of squared distances to two triangle vertices equals the difference of squared
distances from the orthogonal projection point. -/
theorem dist_vertex_sq_sub_eq_orthProjPoint (T : Triangle ℝ P) (i j : Fin 3) (p : P) :
    dist (T.points i) p ^ 2 - dist (T.points j) p ^ 2 =
      dist (T.points i) (T.orthProjPoint p) ^ 2 - dist (T.points j) (T.orthProjPoint p) ^ 2 := by
  rw [T.dist_vertex_sq_eq_dist_orthProjPoint_sq_add i p,
    T.dist_vertex_sq_eq_dist_orthProjPoint_sq_add j p]
  ring

/-- Heron's identity for a Euclidean triangle in `16 * T.volume ^ 2` form. -/
theorem sixteen_mul_volume_sq_eq_heron (T : Triangle ℝ P) :
    16 * T.volume ^ 2 =
      2 * (dist (T.points 0) (T.points 1) ^ 2 * dist (T.points 1) (T.points 2) ^ 2 +
        dist (T.points 1) (T.points 2) ^ 2 * dist (T.points 2) (T.points 0) ^ 2 +
        dist (T.points 2) (T.points 0) ^ 2 * dist (T.points 0) (T.points 1) ^ 2) -
      (dist (T.points 0) (T.points 1) ^ 4 + dist (T.points 1) (T.points 2) ^ 4 +
        dist (T.points 2) (T.points 0) ^ 4) := by
  have hheron := Affine.simplexVol_two_sq_heron T.points
  rw [Affine.simplexVol_of_affineIndependent T.independent] at hheron
  have hT : (Affine.Simplex.mk T.points T.independent) = T := rfl
  rw [hT, dist_comm (T.points 0) (T.points 2)] at hheron
  linarith

private lemma two_mul_inner_vsub_eq (A B C : P) :
    2 * ⟪B -ᵥ A, C -ᵥ A⟫ = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
  have hbc : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
  rw [dist_comm B C, dist_eq_norm_vsub V C B, hbc, norm_sub_sq_real, real_inner_comm (C -ᵥ A),
    dist_comm A B, dist_eq_norm_vsub V B A, dist_comm A C, dist_eq_norm_vsub V C A]
  ring

private lemma dist_sq_sub_vertex_of_mem_affineSpan (T : Triangle ℝ P) {H : P}
    (hH : H ∈ affineSpan ℝ (Set.range T.points)) :
    dist (T.points 2) H ^ 2 - dist (T.points 0) H ^ 2 =
      dist (T.points 2) (T.points 0) ^ 2 * barycentricCoord T H 0 +
      (dist (T.points 1) (T.points 2) ^ 2 - dist (T.points 0) (T.points 1) ^ 2) *
        barycentricCoord T H 1 -
      dist (T.points 2) (T.points 0) ^ 2 * barycentricCoord T H 2 ∧
    dist (T.points 0) H ^ 2 - dist (T.points 1) H ^ 2 =
      -(dist (T.points 0) (T.points 1) ^ 2) * barycentricCoord T H 0 +
      dist (T.points 0) (T.points 1) ^ 2 * barycentricCoord T H 1 +
      (dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 1) (T.points 2) ^ 2) *
        barycentricCoord T H 2 := by
  have hsum :
      barycentricCoord T H 0 + barycentricCoord T H 1 + barycentricCoord T H 2 = 1 := by
    have hs := sum_barycentricCoord_eq_one T hH
    simpa [Fin.sum_univ_three, add_assoc] using hs
  have hv : H -ᵥ T.points 0 =
      barycentricCoord T H 1 • (T.points 1 -ᵥ T.points 0) +
      barycentricCoord T H 2 • (T.points 2 -ᵥ T.points 0) := by
    have h0 := T.vsub_eq_sum_barycentricCoord_smul hH (T.points 0)
    rw [Fin.sum_univ_three] at h0
    simpa [vsub_self, smul_zero, zero_add] using h0
  have h12 : 2 * ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫ =
      dist (T.points 0) (T.points 1) ^ 2 + dist (T.points 2) (T.points 0) ^ 2 -
        dist (T.points 1) (T.points 2) ^ 2 := by
    rw [two_mul_inner_vsub_eq (T.points 0) (T.points 1) (T.points 2),
      dist_comm (T.points 0) (T.points 2)]
  have hnorm1 : ‖T.points 1 -ᵥ T.points 0‖ ^ 2 = dist (T.points 0) (T.points 1) ^ 2 := by
    rw [← dist_eq_norm_vsub V, dist_comm]
  have hnorm2 : ‖T.points 2 -ᵥ T.points 0‖ ^ 2 = dist (T.points 2) (T.points 0) ^ 2 := by
    rw [← dist_eq_norm_vsub V]
  have hdiff20 : dist (T.points 2) H ^ 2 - dist (T.points 0) H ^ 2 =
      ‖T.points 2 -ᵥ T.points 0‖ ^ 2 - 2 * ⟪H -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫ := by
    rw [dist_comm (T.points 2) H, dist_comm (T.points 0) H,
      dist_eq_norm_vsub V H (T.points 2), dist_eq_norm_vsub V H (T.points 0)]
    have hsub : H -ᵥ T.points 2 = (H -ᵥ T.points 0) - (T.points 2 -ᵥ T.points 0) :=
      (vsub_sub_vsub_cancel_right H (T.points 2) (T.points 0)).symm
    rw [hsub, norm_sub_sq_real]
    ring
  have hdiff10 : dist (T.points 1) H ^ 2 - dist (T.points 0) H ^ 2 =
      ‖T.points 1 -ᵥ T.points 0‖ ^ 2 - 2 * ⟪H -ᵥ T.points 0, T.points 1 -ᵥ T.points 0⟫ := by
    rw [dist_comm (T.points 1) H, dist_comm (T.points 0) H,
      dist_eq_norm_vsub V H (T.points 1), dist_eq_norm_vsub V H (T.points 0)]
    have hsub : H -ᵥ T.points 1 = (H -ᵥ T.points 0) - (T.points 1 -ᵥ T.points 0) :=
      (vsub_sub_vsub_cancel_right H (T.points 1) (T.points 0)).symm
    rw [hsub, norm_sub_sq_real]
    ring
  have hinner2 : 2 * ⟪H -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫ =
      barycentricCoord T H 1 * (dist (T.points 0) (T.points 1) ^ 2 +
        dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 1) (T.points 2) ^ 2) +
      2 * barycentricCoord T H 2 * dist (T.points 2) (T.points 0) ^ 2 := by
    rw [hv, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hnorm2]
    simp only [starRingEnd_apply, star_trivial]
    have hterm :
        2 * (barycentricCoord T H 1 * ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫) =
          barycentricCoord T H 1 * (2 * ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫) := by
      ring
    rw [mul_add, hterm, h12]
    ring
  have hinner1 : 2 * ⟪H -ᵥ T.points 0, T.points 1 -ᵥ T.points 0⟫ =
      2 * barycentricCoord T H 1 * dist (T.points 0) (T.points 1) ^ 2 +
      barycentricCoord T H 2 * (dist (T.points 0) (T.points 1) ^ 2 +
        dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 1) (T.points 2) ^ 2) := by
    rw [hv, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hnorm1]
    simp only [starRingEnd_apply, star_trivial]
    have hterm :
        2 * (barycentricCoord T H 2 * ⟪T.points 2 -ᵥ T.points 0, T.points 1 -ᵥ T.points 0⟫) =
          barycentricCoord T H 2 * (2 * ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫) := by
      rw [real_inner_comm]
      ring
    rw [mul_add, hterm, h12]
    ring
  constructor
  · rw [hdiff20, hnorm2, hinner2]
    have h1 : barycentricCoord T H 0 = 1 - barycentricCoord T H 1 - barycentricCoord T H 2 := by
      linarith
    rw [h1]
    ring
  · have h1 : barycentricCoord T H 0 = 1 - barycentricCoord T H 1 - barycentricCoord T H 2 := by
      linarith
    have hneg : dist (T.points 0) H ^ 2 - dist (T.points 1) H ^ 2 =
        -(dist (T.points 1) H ^ 2 - dist (T.points 0) H ^ 2) := by ring
    rw [hneg, hdiff10, hnorm1, hinner1, h1]
    ring

/-- The $3 \times 3$ linear system matrix determining the barycentric coordinates of the
orthogonal projection of any ambient point onto a triangle `T`. -/
noncomputable def projSystemMatrix (T : Triangle ℝ P) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 1, 1],
    ![dist (T.points 2) (T.points 0) ^ 2,
      dist (T.points 1) (T.points 2) ^ 2 - dist (T.points 0) (T.points 1) ^ 2,
      -(dist (T.points 2) (T.points 0) ^ 2)],
    ![-(dist (T.points 0) (T.points 1) ^ 2),
      dist (T.points 0) (T.points 1) ^ 2,
      dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 1) (T.points 2) ^ 2]]

/-- Definitional unfolding of `Affine.Triangle.projSystemMatrix`. -/
theorem projSystemMatrix_def (T : Triangle ℝ P) :
    T.projSystemMatrix =
      ![![1, 1, 1],
        ![dist (T.points 2) (T.points 0) ^ 2,
          dist (T.points 1) (T.points 2) ^ 2 - dist (T.points 0) (T.points 1) ^ 2,
          -(dist (T.points 2) (T.points 0) ^ 2)],
        ![-(dist (T.points 0) (T.points 1) ^ 2),
          dist (T.points 0) (T.points 1) ^ 2,
          dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 1) (T.points 2) ^ 2]] := by
  rfl

/-- The determinant of `T.projSystemMatrix` equals `16 * T.volume ^ 2`. -/
theorem det_projSystemMatrix (T : Triangle ℝ P) :
    T.projSystemMatrix.det = 16 * T.volume ^ 2 := by
  rw [Matrix.det_fin_three, projSystemMatrix_def, sixteen_mul_volume_sq_eq_heron]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The projection linear system matrix `T.projSystemMatrix` has unit determinant. -/
theorem isUnit_det_projSystemMatrix (T : Triangle ℝ P) :
    IsUnit T.projSystemMatrix.det := by
  rw [det_projSystemMatrix]
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 T.volume_pos.ne')).isUnit

/-- The projection linear system satisfies
`M * α(H) = (1, d(P₂, p)² - d(P₀, p)², d(P₀, p)² - d(P₁, p)²)`. -/
theorem projSystemMatrix_mulVec_barycentricCoord_orthProjPoint (T : Triangle ℝ P) (p : P) :
    T.projSystemMatrix.mulVec (barycentricCoord T (T.orthProjPoint p)) =
      ![1, dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2,
        dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2] := by
  have hmem := T.orthProjPoint_mem_affineSpan p
  have hsum := sum_barycentricCoord_eq_one T hmem
  have hlin := dist_sq_sub_vertex_of_mem_affineSpan T hmem
  have hi0 :
      T.projSystemMatrix.mulVec (barycentricCoord T (T.orthProjPoint p)) 0 =
        ![1, dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2,
          dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2] 0 := by
    simp only [projSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hi1 :
      T.projSystemMatrix.mulVec (barycentricCoord T (T.orthProjPoint p)) 1 =
        ![1, dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2,
          dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2] 1 := by
    simp only [projSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 2 0 p, hlin.1]
    ring
  have hi2 :
      T.projSystemMatrix.mulVec (barycentricCoord T (T.orthProjPoint p)) 2 =
        ![1, dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2,
          dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2] 2 := by
    simp only [projSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 0 1 p, hlin.2]
  ext i
  fin_cases i
  · exact hi0
  · exact hi1
  · exact hi2

/-- Matrix-inverse formula for the barycentric coordinates of `T.orthProjPoint p`. -/
theorem barycentricCoord_orthProjPoint_eq_projSystemMatrix_inv_mulVec (T : Triangle ℝ P) (p : P) :
    barycentricCoord T (T.orthProjPoint p) =
      T.projSystemMatrix⁻¹.mulVec
        ![1, dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2,
          dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2] := by
  rw [← T.projSystemMatrix_mulVec_barycentricCoord_orthProjPoint p, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ T.isUnit_det_projSystemMatrix, Matrix.one_mulVec]

private lemma barycentricCoord_orthProjPoint_mul_eight_vol_sq (T : Triangle ℝ P) (p : P) :
    8 * T.volume ^ 2 * barycentricCoord T (T.orthProjPoint p) 0 =
      (T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
        dist (T.points 1) (T.points 2) ^ 2 +
      (T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
        (dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2) +
      (T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
        (dist (T.points 1) p ^ 2 - dist (T.points 0) p ^ 2) ∧
    8 * T.volume ^ 2 * barycentricCoord T (T.orthProjPoint p) 1 =
      (T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
        dist (T.points 2) (T.points 0) ^ 2 +
      (T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
        (dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2) +
      (T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
        (dist (T.points 2) p ^ 2 - dist (T.points 1) p ^ 2) ∧
    8 * T.volume ^ 2 * barycentricCoord T (T.orthProjPoint p) 2 =
      (T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
        dist (T.points 0) (T.points 1) ^ 2 +
      (T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
        (dist (T.points 1) p ^ 2 - dist (T.points 2) p ^ 2) +
      (T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
        (dist (T.points 0) p ^ 2 - dist (T.points 2) p ^ 2) := by
  have hmem := T.orthProjPoint_mem_affineSpan p
  have hsum : barycentricCoord T (T.orthProjPoint p) 0 +
      barycentricCoord T (T.orthProjPoint p) 1 +
      barycentricCoord T (T.orthProjPoint p) 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_barycentricCoord_eq_one T hmem
  have h0 : barycentricCoord T (T.orthProjPoint p) 0 =
      1 - barycentricCoord T (T.orthProjPoint p) 1 -
        barycentricCoord T (T.orthProjPoint p) 2 := by linarith
  have hlin := dist_sq_sub_vertex_of_mem_affineSpan T hmem
  have hd20 := T.dist_vertex_sq_sub_eq_orthProjPoint 2 0 p
  have hd01 := T.dist_vertex_sq_sub_eq_orthProjPoint 0 1 p
  have hd10 : dist (T.points 1) p ^ 2 - dist (T.points 0) p ^ 2 =
      -(dist (T.points 0) (T.orthProjPoint p) ^ 2 - dist (T.points 1) (T.orthProjPoint p) ^ 2) := by
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 1 0 p]; ring
  have hd21 : dist (T.points 2) p ^ 2 - dist (T.points 1) p ^ 2 =
      (dist (T.points 2) (T.orthProjPoint p) ^ 2 - dist (T.points 0) (T.orthProjPoint p) ^ 2) +
      (dist (T.points 0) (T.orthProjPoint p) ^ 2 - dist (T.points 1) (T.orthProjPoint p) ^ 2) := by
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 2 1 p]; ring
  have hd12 : dist (T.points 1) p ^ 2 - dist (T.points 2) p ^ 2 =
      -((dist (T.points 2) (T.orthProjPoint p) ^ 2 - dist (T.points 0) (T.orthProjPoint p) ^ 2) +
        (dist (T.points 0) (T.orthProjPoint p) ^ 2 -
          dist (T.points 1) (T.orthProjPoint p) ^ 2)) := by
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 1 2 p]; ring
  have hd02 : dist (T.points 0) p ^ 2 - dist (T.points 2) p ^ 2 =
      -(dist (T.points 2) (T.orthProjPoint p) ^ 2 - dist (T.points 0) (T.orthProjPoint p) ^ 2) := by
    rw [T.dist_vertex_sq_sub_eq_orthProjPoint 0 2 p]; ring
  have hvol8 : 8 * T.volume ^ 2 = (1 / 2 : ℝ) * (16 * T.volume ^ 2) := by ring
  rw [hvol8, T.sixteen_mul_volume_sq_eq_heron, edgeSqHalfSum_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd20, hd10, hlin.1, hlin.2, h0]; ring
  · rw [hd01, hd21, hlin.1, hlin.2, h0]; ring
  · rw [hd12, hd02, hlin.1, hlin.2, h0]; ring

/-- Explicit closed-form formula for the zeroth barycentric coordinate of `T.orthProjPoint p`. -/
theorem barycentricCoord_orthProjPoint_zero (T : Triangle ℝ P) (p : P) :
    barycentricCoord T (T.orthProjPoint p) 0 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
          dist (T.points 1) (T.points 2) ^ 2 +
        (T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
          (dist (T.points 2) p ^ 2 - dist (T.points 0) p ^ 2) +
        (T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
          (dist (T.points 1) p ^ 2 - dist (T.points 0) p ^ 2)) := by
  have hvol : 8 * T.volume ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 T.volume_pos.ne')
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hvol]
  exact (barycentricCoord_orthProjPoint_mul_eight_vol_sq T p).1

/-- Explicit closed-form formula for the first barycentric coordinate of `T.orthProjPoint p`. -/
theorem barycentricCoord_orthProjPoint_one (T : Triangle ℝ P) (p : P) :
    barycentricCoord T (T.orthProjPoint p) 1 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
          dist (T.points 2) (T.points 0) ^ 2 +
        (T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
          (dist (T.points 0) p ^ 2 - dist (T.points 1) p ^ 2) +
        (T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
          (dist (T.points 2) p ^ 2 - dist (T.points 1) p ^ 2)) := by
  have hvol : 8 * T.volume ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 T.volume_pos.ne')
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hvol]
  exact (barycentricCoord_orthProjPoint_mul_eight_vol_sq T p).2.1

/-- Explicit closed-form formula for the second barycentric coordinate of `T.orthProjPoint p`. -/
theorem barycentricCoord_orthProjPoint_two (T : Triangle ℝ P) (p : P) :
    barycentricCoord T (T.orthProjPoint p) 2 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
          dist (T.points 0) (T.points 1) ^ 2 +
        (T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
          (dist (T.points 1) p ^ 2 - dist (T.points 2) p ^ 2) +
        (T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
          (dist (T.points 0) p ^ 2 - dist (T.points 2) p ^ 2)) := by
  have hvol : 8 * T.volume ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 T.volume_pos.ne')
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hvol]
  exact (barycentricCoord_orthProjPoint_mul_eight_vol_sq T p).2.2

/-- When a point `p` is equidistant from all three vertices of `T`, its orthogonal projection onto
`T` is `T.circumcenter`. -/
theorem orthProjPoint_eq_circumcenter_of_dist_eq (T : Triangle ℝ P) {p : P} {r : ℝ}
    (hr : ∀ k : Fin 3, dist (T.points k) p = r) :
    T.orthProjPoint p = T.circumcenter := by
  rw [T.orthProjPoint_eq_orthogonalProjectionSpan p]
  exact T.orthogonalProjection_eq_circumcenter_of_dist_eq hr

/-- Zeroth barycentric coordinate of the circumcenter of a triangle `T`. -/
theorem barycentricCoord_circumcenter_zero (T : Triangle ℝ P) :
    barycentricCoord T T.circumcenter 0 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 1) (T.points 2) ^ 2) *
          dist (T.points 1) (T.points 2) ^ 2) := by
  have hproj : T.orthProjPoint T.circumcenter = T.circumcenter :=
    T.orthProjPoint_of_mem_affineSpan T.circumcenter_mem_affineSpan
  have h := T.barycentricCoord_orthProjPoint_zero T.circumcenter
  rw [hproj, T.dist_circumcenter_eq_circumradius 0, T.dist_circumcenter_eq_circumradius 1,
    T.dist_circumcenter_eq_circumradius 2] at h
  simpa using h

/-- First barycentric coordinate of the circumcenter of a triangle `T`. -/
theorem barycentricCoord_circumcenter_one (T : Triangle ℝ P) :
    barycentricCoord T T.circumcenter 1 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 2) (T.points 0) ^ 2) *
          dist (T.points 2) (T.points 0) ^ 2) := by
  have hproj : T.orthProjPoint T.circumcenter = T.circumcenter :=
    T.orthProjPoint_of_mem_affineSpan T.circumcenter_mem_affineSpan
  have h := T.barycentricCoord_orthProjPoint_one T.circumcenter
  rw [hproj, T.dist_circumcenter_eq_circumradius 0, T.dist_circumcenter_eq_circumradius 1,
    T.dist_circumcenter_eq_circumradius 2] at h
  simpa using h

/-- Second barycentric coordinate of the circumcenter of a triangle `T`. -/
theorem barycentricCoord_circumcenter_two (T : Triangle ℝ P) :
    barycentricCoord T T.circumcenter 2 =
      (1 / (8 * T.volume ^ 2)) *
        ((T.edgeSqHalfSum - dist (T.points 0) (T.points 1) ^ 2) *
          dist (T.points 0) (T.points 1) ^ 2) := by
  have hproj : T.orthProjPoint T.circumcenter = T.circumcenter :=
    T.orthProjPoint_of_mem_affineSpan T.circumcenter_mem_affineSpan
  have h := T.barycentricCoord_orthProjPoint_two T.circumcenter
  rw [hproj, T.dist_circumcenter_eq_circumradius 0, T.dist_circumcenter_eq_circumradius 1,
    T.dist_circumcenter_eq_circumradius 2] at h
  simpa using h

end TriangleOrthProj

end Affine.Triangle

namespace Affine.Simplex

section FaceEmbeddingAndCenters

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Reindexing a simplex permutes barycentric coordinates by `e.symm`. -/
theorem barycentricCoord_reindex {m n : ℕ} (S : Simplex ℝ P n) (e : Fin (n + 1) ≃ Fin (m + 1))
    {p : P} (hp : p ∈ affineSpan ℝ (Set.range S.points)) (j : Fin (m + 1)) :
    barycentricCoord (S.reindex e) p j = barycentricCoord S p (e.symm j) := by
  have hsum : ∑ k : Fin (m + 1), barycentricCoord S p (e.symm k) = 1 := by
    rw [Equiv.sum_comp e.symm (barycentricCoord S p)]
    exact sum_barycentricCoord_eq_one S hp
  have hcomb : p = Finset.univ.affineCombination ℝ (S.reindex e).points
      (fun k ↦ barycentricCoord S p (e.symm k)) := by
    have hp_comb := (affineCombination_barycentricCoord S hp).symm
    conv_lhs => rw [hp_comb]
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (sum_barycentricCoord_eq_one S hp) (S.points 0),
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum (S.points 0)]
    congr 1
    simp only [Finset.weightedVSubOfPoint_apply, Simplex.reindex_points, Function.comp_apply]
    exact (Equiv.sum_comp e.symm
      (fun k ↦ barycentricCoord S p k • (S.points k -ᵥ S.points 0))).symm
  have hbc := ((S.reindex e).barycentricCoord_eq_iff_affineCombination p hsum).mp hcomb
  exact congrFun hbc.2 j

/-- Any point in the affine span of an opposite face `S.faceOpposite i` lies in the affine span
of `S`. -/
theorem affineSpan_faceOpposite_subset {n : ℕ} [NeZero n] (S : Simplex ℝ P n) (i : Fin (n + 1)) :
    (affineSpan ℝ (Set.range (S.faceOpposite i).points) : Set P) ⊆
      affineSpan ℝ (Set.range S.points) := by
  refine affineSpan_mono ℝ ?_
  rintro x ⟨m, rfl⟩
  exact ⟨i.succAbove (Fin.cast (Nat.succ_pred_eq_of_pos (NeZero.pos n)) m),
    (S.faceOpposite_point_eq_point_succAbove i m).symm⟩

/-- Every point on the affine span of `S.faceOpposite i` has zero `i`-th barycentric coordinate
in `S`. -/
theorem barycentricCoord_faceOpposite_self {n : ℕ} [NeZero n] (S : Simplex ℝ P n)
    (i : Fin (n + 1)) {q : P} (hq : q ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points)) :
    barycentricCoord S q i = 0 :=
  (S.mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero
    (S.affineSpan_faceOpposite_subset i hq) i).mp hq

/-- Embedding face barycentric coordinates into simplex barycentric coordinates: for any point `q`
in the affine span of `S.faceOpposite i`, the `(i.succAbove m)`-th coordinate in `S` equals the
`m`-th coordinate in `S.faceOpposite i`. -/
theorem barycentricCoord_faceOpposite_succAbove {n : ℕ} (S : Simplex ℝ P (n + 1))
    (i : Fin (n + 2)) {q : P} (hq : q ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points))
    (m : Fin (n + 1)) :
    barycentricCoord S q (i.succAbove m) = barycentricCoord (S.faceOpposite i) q m := by
  let w : Fin (n + 2) → ℝ := i.insertNth 0 (barycentricCoord (S.faceOpposite i) q)
  have hqS : q ∈ affineSpan ℝ (Set.range S.points) := S.affineSpan_faceOpposite_subset i hq
  have hwi : w i = 0 := by
    simp [w]
  have hw_succ : ∀ r : Fin (n + 1),
      w (i.succAbove r) = barycentricCoord (S.faceOpposite i) q r :=
    fun r ↦ by simp [w]
  have hw_sum : ∑ j : Fin (n + 2), w j = 1 := by
    rw [Fin.sum_univ_succAbove _ i, hwi, zero_add]
    simp_rw [hw_succ]
    exact sum_barycentricCoord_eq_one (S.faceOpposite i) hq
  have hv : q -ᵥ S.points i = ∑ j : Fin (n + 2), w j • (S.points j -ᵥ S.points i) := by
    rw [Fin.sum_univ_succAbove _ i, hwi, zero_smul, zero_add]
    simp_rw [hw_succ]
    rw [(S.faceOpposite i).vsub_eq_sum_barycentricCoord_smul hq (S.points i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [S.faceOpposite_point_eq_point_succAbove i r]
    rfl
  have hbw := (S.barycentricCoord_eq_iff_sum_smul_vsub hqS hw_sum (S.points i)).mpr hv
  rw [congrFun hbw (i.succAbove m), hw_succ m]

/-- Every barycentric coordinate of the centroid of an `n`-simplex equals `1 / (n + 1)`. -/
theorem barycentricCoord_centroid_eq {n : ℕ} (S : Simplex ℝ P n) (j : Fin (n + 1)) :
    barycentricCoord S S.centroid j = 1 / (n + 1 : ℝ) := by
  have hsum : ∑ _ : Fin (n + 1), (1 / (n + 1 : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simpa [Nat.cast_add, Nat.cast_one] using mul_inv_cancel₀ hne
  have hcent : S.centroid = Finset.univ.affineCombination ℝ S.points (fun _ ↦ 1 / (n + 1 : ℝ)) := by
    rw [Simplex.centroid, Finset.centroid_def]
    congr 1
    ext k
    simp [Finset.centroidWeights, one_div]
  rw [hcent, barycentricCoord_affineCombination S hsum]

/-- Every barycentric coordinate of the incenter of an `n`-simplex (`n ≥ 1`) equals the ratio of
the opposite face volume to the total boundary volume. -/
theorem barycentricCoord_incenter_eq {n : ℕ} [NeZero n] (S : Simplex ℝ P n) (j : Fin (n + 1)) :
    barycentricCoord S S.incenter j =
      (S.faceOpposite j).volume / ∑ k : Fin (n + 1), (S.faceOpposite k).volume := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnv : (n : ℝ) * S.volume ≠ 0 := mul_ne_zero hn_pos.ne' S.volume_pos.ne'
  have hterm : ∀ k : Fin (n + 1),
      S.excenterWeightsUnnorm ∅ k = (S.faceOpposite k).volume / ((n : ℝ) * S.volume) := by
    intro k
    rw [S.excenterWeightsUnnorm_empty_apply k]
    have hveq : S.volume = (n : ℝ)⁻¹ * S.height k * (S.faceOpposite k).volume := S.volume_eq k
    have hh : S.height k ≠ 0 := (S.height_pos k).ne'
    have hmul : S.height k * (S.faceOpposite k).volume = (n : ℝ) * S.volume := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn0] at hveq
      linarith
    rw [eq_div_iff hnv, inv_mul_eq_iff_eq_mul₀ hh, ← hmul, mul_comm]
  have hsum_face_pos : 0 < ∑ k : Fin (n + 1), (S.faceOpposite k).volume :=
    Finset.sum_pos (fun k _ ↦ (S.faceOpposite k).volume_pos) Finset.univ_nonempty
  have hsum_unnorm : ∑ k : Fin (n + 1), S.excenterWeightsUnnorm ∅ k =
      (∑ k : Fin (n + 1), (S.faceOpposite k).volume) / ((n : ℝ) * S.volume) := by
    simp_rw [hterm, ← Finset.sum_div]
  have hw_eq : S.excenterWeights ∅ =
      fun k ↦ (S.faceOpposite k).volume / ∑ r : Fin (n + 1), (S.faceOpposite r).volume := by
    ext k
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hterm k, hsum_unnorm]
    field_simp [hnv, hsum_face_pos.ne']
  have hsum_w : ∑ k : Fin (n + 1),
      (S.faceOpposite k).volume / ∑ r : Fin (n + 1), (S.faceOpposite r).volume = 1 := by
    rw [← Finset.sum_div, div_self hsum_face_pos.ne']
  rw [S.incenter_eq_affineCombination, hw_eq, barycentricCoord_affineCombination S hsum_w]

end FaceEmbeddingAndCenters

section TetrahedronFaceProjection

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Affine transition law for face orthogonal projections in face barycentric coordinates:
for any `P₀` in the affine span of a tetrahedron `S`, face `i`, and face vertex `m`,
$\alpha_m(P_{i,H}) = \beta_{i.\mathrm{succAbove}\ m}(P_0) + \beta_i(P_0)\,\alpha_m(V_{i,H})$. -/
theorem faceOpposite_barycentricCoord_orthProjPoint (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) (i : Fin 4) (m : Fin 3) :
    barycentricCoord (S.faceOpposite i) (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) m =
      barycentricCoord S P₀ (i.succAbove m) +
        barycentricCoord S P₀ i *
          barycentricCoord (S.faceOpposite i)
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) m := by
  let T : Triangle ℝ P := S.faceOpposite i
  let w : Fin 3 → ℝ := fun r ↦
    barycentricCoord S P₀ (i.succAbove r) +
      barycentricCoord S P₀ i * barycentricCoord T (T.orthProjPoint (S.points i)) r
  have hsplit : barycentricCoord S P₀ i + ∑ r : Fin 3, barycentricCoord S P₀ (i.succAbove r) =
      ∑ j : Fin 4, barycentricCoord S P₀ j := by
    fin_cases i <;>
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove] <;>
      norm_num <;> ring
  have hwsum : ∑ r : Fin 3, w r = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_barycentricCoord_eq_one T (T.orthProjPoint_mem_affineSpan (S.points i))]
    rw [mul_one, add_comm, hsplit, sum_barycentricCoord_eq_one S hP₀]
  have hP₀_comb := (affineCombination_barycentricCoord S hP₀).symm
  have hproj : T.orthProjPoint P₀ = Finset.univ.affineCombination ℝ T.points w := by
    have hproj1 := T.orthProjPoint_affineCombination Finset.univ S.points
      (barycentricCoord S P₀) (sum_barycentricCoord_eq_one S hP₀)
    rw [← hP₀_comb] at hproj1
    rw [hproj1,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (sum_barycentricCoord_eq_one S hP₀) (S.points i),
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum (S.points i)]
    congr 1
    simp only [Finset.weightedVSubOfPoint_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have himg : Finset.univ.map i.succAboveEmb = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_succAboveEmb, true_and,
        Finset.mem_erase, Fin.exists_succAbove_eq_iff, ne_eq, and_true]
    rw [← himg, Finset.sum_map]
    have hvi : T.orthProjPoint (S.points i) -ᵥ S.points i =
        ∑ r : Fin 3, barycentricCoord T (T.orthProjPoint (S.points i)) r •
          (T.points r -ᵥ S.points i) :=
      T.vsub_eq_sum_barycentricCoord_smul (T.orthProjPoint_mem_affineSpan (S.points i)) (S.points i)
    rw [hvi, Finset.smul_sum]
    have hfix : ∀ r : Fin 3, T.orthProjPoint (S.points (i.succAbove r)) = T.points r := by
      intro r
      have hpt : T.points r = S.points (i.succAbove r) := by
        simpa using S.faceOpposite_point_eq_point_succAbove i r
      rw [← hpt]
      exact T.orthProjPoint_vertex r
    simp only [Fin.coe_succAboveEmb, hfix, smul_smul, w, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
  have hbc := (T.barycentricCoord_eq_iff_affineCombination (T.orthProjPoint P₀) hwsum).mp hproj
  exact congrFun hbc.2 m

/-- Tetrahedral barycentric coordinate `(i.succAbove m)` of the face projection of `P₀`. -/
theorem barycentricCoord_faceOpposite_orthProjPoint_succAbove (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) (i : Fin 4) (m : Fin 3) :
    barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove m) =
      barycentricCoord S P₀ (i.succAbove m) +
        barycentricCoord S P₀ i *
          barycentricCoord S
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove m) := by
  let T : Triangle ℝ P := S.faceOpposite i
  rw [S.barycentricCoord_faceOpposite_succAbove i (T.orthProjPoint_mem_affineSpan P₀) m,
    S.barycentricCoord_faceOpposite_succAbove i (T.orthProjPoint_mem_affineSpan (S.points i)) m]
  exact S.faceOpposite_barycentricCoord_orthProjPoint hP₀ i m

/-- Tetrahedral barycentric coordinate `i` of the face projection of `P₀` onto face `i` is zero. -/
theorem barycentricCoord_faceOpposite_orthProjPoint_self (S : Simplex ℝ P 3) (i : Fin 4)
    (P₀ : P) :
    barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i = 0 :=
  S.barycentricCoord_faceOpposite_self i
    (Affine.Triangle.orthProjPoint_mem_affineSpan (S.faceOpposite i) P₀)

/-- The $3 \times 4$ affine transition matrix mapping tetrahedral barycentric coordinates
`(β_{succAbove 0}, β_{succAbove 1}, β_{succAbove 2}, β_i)` to face-projection barycentric
coordinates on `S.faceOpposite i`. -/
noncomputable def faceProjTransitionMatrix3x4 (S : Simplex ℝ P 3) (i : Fin 4) :
    Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1, 0, 0,
      barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 0],
    ![0, 1, 0,
      barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 1],
    ![0, 0, 1,
      barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 2]]

/-- Definitional unfolding of `Affine.Simplex.faceProjTransitionMatrix3x4`. -/
theorem faceProjTransitionMatrix3x4_def (S : Simplex ℝ P 3) (i : Fin 4) :
    S.faceProjTransitionMatrix3x4 i =
      ![![1, 0, 0,
          barycentricCoord (S.faceOpposite i)
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 0],
        ![0, 1, 0,
          barycentricCoord (S.faceOpposite i)
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 1],
        ![0, 0, 1,
          barycentricCoord (S.faceOpposite i)
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) 2]] := by
  rfl

/-- $3 \times 4$ matrix form of the face orthogonal projection transition law. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_eq_mulVec (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i) (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) =
      (S.faceProjTransitionMatrix3x4 i).mulVec
        ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
          barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] := by
  have hm0 :
      barycentricCoord (S.faceOpposite i)
          (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) 0 =
        (S.faceProjTransitionMatrix3x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 0 := by
    simp only [faceProjTransitionMatrix3x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.faceOpposite_barycentricCoord_orthProjPoint hP₀ i 0]
    ring
  have hm1 :
      barycentricCoord (S.faceOpposite i)
          (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) 1 =
        (S.faceProjTransitionMatrix3x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 1 := by
    simp only [faceProjTransitionMatrix3x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.faceOpposite_barycentricCoord_orthProjPoint hP₀ i 1]
    ring
  have hm2 :
      barycentricCoord (S.faceOpposite i)
          (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) 2 =
        (S.faceProjTransitionMatrix3x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 2 := by
    simp only [faceProjTransitionMatrix3x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.faceOpposite_barycentricCoord_orthProjPoint hP₀ i 2]
    ring
  ext m
  fin_cases m
  · exact hm0
  · exact hm1
  · exact hm2

/-- The $4 \times 4$ tetrahedral transition matrix mapping
`(β_{succAbove 0}, β_{succAbove 1}, β_{succAbove 2}, β_i)` of `P₀` to those of its projection
onto `S.faceOpposite i`. -/
noncomputable def faceProjTransitionMatrix4x4 (S : Simplex ℝ P 3) (i : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0,
      barycentricCoord S
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 0)],
    ![0, 1, 0,
      barycentricCoord S
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 1)],
    ![0, 0, 1,
      barycentricCoord S
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 2)],
    ![0, 0, 0,
      barycentricCoord S
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) i]]

/-- Definitional unfolding of `Affine.Simplex.faceProjTransitionMatrix4x4`. -/
theorem faceProjTransitionMatrix4x4_def (S : Simplex ℝ P 3) (i : Fin 4) :
    S.faceProjTransitionMatrix4x4 i =
      ![![1, 0, 0,
          barycentricCoord S
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 0)],
        ![0, 1, 0,
          barycentricCoord S
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 1)],
        ![0, 0, 1,
          barycentricCoord S
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) (i.succAbove 2)],
        ![0, 0, 0,
          barycentricCoord S
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) i]] := by
  rfl

/-- $4 \times 4$ matrix form of the tetrahedral face orthogonal projection transition law. -/
theorem barycentricCoord_faceOpposite_orthProjPoint_eq_mulVec (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) (i : Fin 4) :
    ![barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 0),
      barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 1),
      barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 2),
      barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i] =
      (S.faceProjTransitionMatrix4x4 i).mulVec
        ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
          barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] := by
  have hm0 :
      ![barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 0),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 1),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 2),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i] 0 =
        (S.faceProjTransitionMatrix4x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 0 := by
    simp only [faceProjTransitionMatrix4x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.barycentricCoord_faceOpposite_orthProjPoint_succAbove hP₀ i 0]
    ring
  have hm1 :
      ![barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 0),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 1),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 2),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i] 1 =
        (S.faceProjTransitionMatrix4x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 1 := by
    simp only [faceProjTransitionMatrix4x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.barycentricCoord_faceOpposite_orthProjPoint_succAbove hP₀ i 1]
    ring
  have hm2 :
      ![barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 0),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 1),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 2),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i] 2 =
        (S.faceProjTransitionMatrix4x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 2 := by
    simp only [faceProjTransitionMatrix4x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.barycentricCoord_faceOpposite_orthProjPoint_succAbove hP₀ i 2]
    ring
  have hm3 :
      ![barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 0),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 1),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) (i.succAbove 2),
        barycentricCoord S (Affine.Triangle.orthProjPoint (S.faceOpposite i) P₀) i] 3 =
        (S.faceProjTransitionMatrix4x4 i).mulVec
          ![barycentricCoord S P₀ (i.succAbove 0), barycentricCoord S P₀ (i.succAbove 1),
            barycentricCoord S P₀ (i.succAbove 2), barycentricCoord S P₀ i] 3 := by
    simp only [faceProjTransitionMatrix4x4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [S.barycentricCoord_faceOpposite_orthProjPoint_self i P₀,
      S.barycentricCoord_faceOpposite_orthProjPoint_self i (S.points i)]
    ring
  ext m
  fin_cases m
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3

/-- The orthogonal projection of a tetrahedron's circumcenter onto any opposite face equals the
circumcenter of that face. -/
theorem orthProjPoint_circumcenter_eq_faceOpposite_circumcenter (S : Simplex ℝ P 3) (i : Fin 4) :
    Affine.Triangle.orthProjPoint (S.faceOpposite i) S.circumcenter =
      (S.faceOpposite i).circumcenter := by
  let T : Triangle ℝ P := S.faceOpposite i
  apply T.orthProjPoint_eq_circumcenter_of_dist_eq (r := S.circumradius)
  intro k
  rw [S.faceOpposite_point_eq_point_succAbove i k]
  exact S.dist_circumcenter_eq_circumradius (i.succAbove k)

/-- Face-barycentric coordinates of the circumcenter's projection onto face `i` (index `0`). -/
theorem faceOpposite_barycentricCoord_orthProjPoint_circumcenter_zero (S : Simplex ℝ P 3)
    (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.circumcenter) 0 =
      (1 / (8 * (S.faceOpposite i).volume ^ 2)) *
        ((Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) *
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  rw [S.orthProjPoint_circumcenter_eq_faceOpposite_circumcenter i]
  exact T.barycentricCoord_circumcenter_zero

/-- Face-barycentric coordinates of the circumcenter's projection onto face `i` (index `1`). -/
theorem faceOpposite_barycentricCoord_orthProjPoint_circumcenter_one (S : Simplex ℝ P 3)
    (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.circumcenter) 1 =
      (1 / (8 * (S.faceOpposite i).volume ^ 2)) *
        ((Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) *
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  rw [S.orthProjPoint_circumcenter_eq_faceOpposite_circumcenter i]
  exact T.barycentricCoord_circumcenter_one

/-- Face-barycentric coordinates of the circumcenter's projection onto face `i` (index `2`). -/
theorem faceOpposite_barycentricCoord_orthProjPoint_circumcenter_two (S : Simplex ℝ P 3)
    (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.circumcenter) 2 =
      (1 / (8 * (S.faceOpposite i).volume ^ 2)) *
        ((Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) *
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  rw [S.orthProjPoint_circumcenter_eq_faceOpposite_circumcenter i]
  exact T.barycentricCoord_circumcenter_two

/-- Face-barycentric coordinate of the centroid's projection onto face `i` in terms of the
opposite vertex projection. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_centroid (S : Simplex ℝ P 3) (i : Fin 4)
    (m : Fin 3) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.centroid) m =
      (1 / 4 : ℝ) * (1 + barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) m) := by
  have hmem : S.centroid ∈ affineSpan ℝ (Set.range S.points) := S.centroid_mem_affineSpan
  rw [S.faceOpposite_barycentricCoord_orthProjPoint hmem i m,
    S.barycentricCoord_centroid_eq (i.succAbove m), S.barycentricCoord_centroid_eq i]
  norm_num
  ring

/-- Explicit closed-form zeroth face-barycentric coordinate of the centroid's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_centroid_zero (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.centroid) 0 =
      (1 / (32 * (S.faceOpposite i).volume ^ 2)) *
        (dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) *
          (dist ((S.faceOpposite i).points 2) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 0) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) *
          (dist ((S.faceOpposite i).points 1) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 0) (S.points i) ^ 2) +
        8 * (S.faceOpposite i).volume ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid i 0,
    T.barycentricCoord_orthProjPoint_zero (S.points i)]
  field_simp [hvol]
  ring

/-- Explicit closed-form first face-barycentric coordinate of the centroid's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_centroid_one (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.centroid) 1 =
      (1 / (32 * (S.faceOpposite i).volume ^ 2)) *
        (dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) *
          (dist ((S.faceOpposite i).points 0) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 1) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) *
          (dist ((S.faceOpposite i).points 2) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 1) (S.points i) ^ 2) +
        8 * (S.faceOpposite i).volume ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid i 1,
    T.barycentricCoord_orthProjPoint_one (S.points i)]
  field_simp [hvol]
  ring

/-- Explicit closed-form second face-barycentric coordinate of the centroid's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_centroid_two (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.centroid) 2 =
      (1 / (32 * (S.faceOpposite i).volume ^ 2)) *
        (dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) *
          (dist ((S.faceOpposite i).points 1) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 2) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) *
          (dist ((S.faceOpposite i).points 0) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 2) (S.points i) ^ 2) +
        8 * (S.faceOpposite i).volume ^ 2) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid i 2,
    T.barycentricCoord_orthProjPoint_two (S.points i)]
  field_simp [hvol]
  ring

/-- Face-barycentric coordinate of the incenter's projection onto face `i` in terms of face areas
and the opposite vertex projection. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_incenter (S : Simplex ℝ P 3) (i : Fin 4)
    (m : Fin 3) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.incenter) m =
      ((S.faceOpposite (i.succAbove m)).volume +
        (S.faceOpposite i).volume *
          barycentricCoord (S.faceOpposite i)
            (Affine.Triangle.orthProjPoint (S.faceOpposite i) (S.points i)) m) /
        ∑ k : Fin 4, (S.faceOpposite k).volume := by
  have hmem : S.incenter ∈ affineSpan ℝ (Set.range S.points) := S.incenter_mem_affineSpan_range
  rw [S.faceOpposite_barycentricCoord_orthProjPoint hmem i m,
    S.barycentricCoord_incenter_eq (i.succAbove m), S.barycentricCoord_incenter_eq i]
  ring

/-- Explicit closed-form zeroth face-barycentric coordinate of the incenter's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_incenter_zero (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.incenter) 0 =
      (1 / (8 * (∑ k : Fin 4, (S.faceOpposite k).volume) * (S.faceOpposite i).volume)) *
        (dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) *
          (dist ((S.faceOpposite i).points 2) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 0) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) *
          (dist ((S.faceOpposite i).points 1) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 0) (S.points i) ^ 2) +
        8 * (S.faceOpposite (i.succAbove 0)).volume * (S.faceOpposite i).volume) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  have hsum : ∑ k : Fin 4, (S.faceOpposite k).volume ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ (S.faceOpposite k).volume_pos) Finset.univ_nonempty).ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_incenter i 0,
    T.barycentricCoord_orthProjPoint_zero (S.points i)]
  field_simp [hvol, hsum]
  ring

/-- Explicit closed-form first face-barycentric coordinate of the incenter's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_incenter_one (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.incenter) 1 =
      (1 / (8 * (∑ k : Fin 4, (S.faceOpposite k).volume) * (S.faceOpposite i).volume)) *
        (dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) *
          (dist ((S.faceOpposite i).points 0) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 1) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) *
          (dist ((S.faceOpposite i).points 2) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 1) (S.points i) ^ 2) +
        8 * (S.faceOpposite (i.succAbove 1)).volume * (S.faceOpposite i).volume) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  have hsum : ∑ k : Fin 4, (S.faceOpposite k).volume ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ (S.faceOpposite k).volume_pos) Finset.univ_nonempty).ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_incenter i 1,
    T.barycentricCoord_orthProjPoint_one (S.points i)]
  field_simp [hvol, hsum]
  ring

/-- Explicit closed-form second face-barycentric coordinate of the incenter's projection onto
face `i`. -/
theorem faceOpposite_barycentricCoord_orthProjPoint_incenter_two (S : Simplex ℝ P 3) (i : Fin 4) :
    barycentricCoord (S.faceOpposite i)
        (Affine.Triangle.orthProjPoint (S.faceOpposite i) S.incenter) 2 =
      (1 / (8 * (∑ k : Fin 4, (S.faceOpposite k).volume) * (S.faceOpposite i).volume)) *
        (dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2 *
          (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
            dist ((S.faceOpposite i).points 0) ((S.faceOpposite i).points 1) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 1) ((S.faceOpposite i).points 2) ^ 2) *
          (dist ((S.faceOpposite i).points 1) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 2) (S.points i) ^ 2) +
        (Affine.Triangle.edgeSqHalfSum (S.faceOpposite i) -
          dist ((S.faceOpposite i).points 2) ((S.faceOpposite i).points 0) ^ 2) *
          (dist ((S.faceOpposite i).points 0) (S.points i) ^ 2 -
            dist ((S.faceOpposite i).points 2) (S.points i) ^ 2) +
        8 * (S.faceOpposite (i.succAbove 2)).volume * (S.faceOpposite i).volume) := by
  let T : Triangle ℝ P := S.faceOpposite i
  have hvol : T.volume ≠ 0 := T.volume_pos.ne'
  have hsum : ∑ k : Fin 4, (S.faceOpposite k).volume ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ (S.faceOpposite k).volume_pos) Finset.univ_nonempty).ne'
  rw [S.faceOpposite_barycentricCoord_orthProjPoint_incenter i 2,
    T.barycentricCoord_orthProjPoint_two (S.points i)]
  field_simp [hvol, hsum]
  ring

end TetrahedronFaceProjection

section Witnesses

private lemma dist_sq_euclideanFin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- On `EuclideanGeometry.regularTetrahedron`, the orthogonal projection of vertex `0` onto
face `0` has equal barycentric coordinates `(1/3, 1/3, 1/3)`. -/
theorem regularTetrahedron_faceZero_orthProj_vertex_zero :
    barycentricCoord (EuclideanGeometry.regularTetrahedron.faceOpposite 0)
      (Affine.Triangle.orthProjPoint (EuclideanGeometry.regularTetrahedron.faceOpposite 0)
        (EuclideanGeometry.regularTetrahedron.points 0)) =
      ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by
  let S := EuclideanGeometry.regularTetrahedron
  let T : Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := S.faceOpposite 0
  have hd01 : dist (T.points 0) (T.points 1) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hd12 : dist (T.points 1) (T.points 2) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hd20 : dist (T.points 2) (T.points 0) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hdp0 : dist (T.points 0) (S.points 0) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hdp1 : dist (T.points 1) (S.points 0) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hdp2 : dist (T.points 2) (S.points 0) ^ 2 = 8 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have h401 : dist (T.points 0) (T.points 1) ^ 4 = (dist (T.points 0) (T.points 1) ^ 2) ^ 2 := by
    ring
  have h412 : dist (T.points 1) (T.points 2) ^ 4 = (dist (T.points 1) (T.points 2) ^ 2) ^ 2 := by
    ring
  have h420 : dist (T.points 2) (T.points 0) ^ 4 = (dist (T.points 2) (T.points 0) ^ 2) ^ 2 := by
    ring
  have hvol : 16 * T.volume ^ 2 = 192 := by
    rw [T.sixteen_mul_volume_sq_eq_heron, h401, h412, h420, hd01, hd12, hd20]
    norm_num
  have hvol8 : 8 * T.volume ^ 2 = 96 := by linarith
  have hdelta : T.edgeSqHalfSum = 12 := by
    rw [T.edgeSqHalfSum_def, hd01, hd12, hd20]
    norm_num
  have h0 : barycentricCoord T (T.orthProjPoint (S.points 0)) 0 = 1 / 3 := by
    rw [T.barycentricCoord_orthProjPoint_zero (S.points 0), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  have h1 : barycentricCoord T (T.orthProjPoint (S.points 0)) 1 = 1 / 3 := by
    rw [T.barycentricCoord_orthProjPoint_one (S.points 0), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  have h2 : barycentricCoord T (T.orthProjPoint (S.points 0)) 2 = 1 / 3 := by
    rw [T.barycentricCoord_orthProjPoint_two (S.points 0), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  ext m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2

/-- On `EuclideanGeometry.orthogonalCornerTetrahedron`, the orthogonal projection of vertex `3`
onto face `3` lands on vertex `0`, with face barycentric coordinates `(1, 0, 0)`, while the
projection of the centroid onto face `3` has non-uniform interior coordinates `(1/2, 1/4, 1/4)`. -/
theorem orthogonalCornerTetrahedron_faceThree_orthProj_witness :
    barycentricCoord (EuclideanGeometry.orthogonalCornerTetrahedron.faceOpposite 3)
      (Affine.Triangle.orthProjPoint (EuclideanGeometry.orthogonalCornerTetrahedron.faceOpposite 3)
        (EuclideanGeometry.orthogonalCornerTetrahedron.points 3)) =
      ![(1 : ℝ), 0, 0] ∧
    barycentricCoord (EuclideanGeometry.orthogonalCornerTetrahedron.faceOpposite 3)
      (Affine.Triangle.orthProjPoint (EuclideanGeometry.orthogonalCornerTetrahedron.faceOpposite 3)
        EuclideanGeometry.orthogonalCornerTetrahedron.centroid) =
      ![(1 / 2 : ℝ), 1 / 4, 1 / 4] := by
  let S := EuclideanGeometry.orthogonalCornerTetrahedron
  let T : Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := S.faceOpposite 3
  have hd01 : dist (T.points 0) (T.points 1) ^ 2 = 1 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hd12 : dist (T.points 1) (T.points 2) ^ 2 = 2 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hd20 : dist (T.points 2) (T.points 0) ^ 2 = 1 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hdp0 : dist (T.points 0) (S.points 3) ^ 2 = 1 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hdp1 : dist (T.points 1) (S.points 3) ^ 2 = 2 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have hdp2 : dist (T.points 2) (S.points 3) ^ 2 = 2 := by
    rw [dist_sq_euclideanFin3]
    simp [T, S, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    norm_num
  have h401 : dist (T.points 0) (T.points 1) ^ 4 = (dist (T.points 0) (T.points 1) ^ 2) ^ 2 := by
    ring
  have h412 : dist (T.points 1) (T.points 2) ^ 4 = (dist (T.points 1) (T.points 2) ^ 2) ^ 2 := by
    ring
  have h420 : dist (T.points 2) (T.points 0) ^ 4 = (dist (T.points 2) (T.points 0) ^ 2) ^ 2 := by
    ring
  have hvol : 16 * T.volume ^ 2 = 4 := by
    rw [T.sixteen_mul_volume_sq_eq_heron, h401, h412, h420, hd01, hd12, hd20]
    norm_num
  have hvol8 : 8 * T.volume ^ 2 = 2 := by linarith
  have hdelta : T.edgeSqHalfSum = 2 := by
    rw [T.edgeSqHalfSum_def, hd01, hd12, hd20]
    norm_num
  have h0 : barycentricCoord T (T.orthProjPoint (S.points 3)) 0 = 1 := by
    rw [T.barycentricCoord_orthProjPoint_zero (S.points 3), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  have h1 : barycentricCoord T (T.orthProjPoint (S.points 3)) 1 = 0 := by
    rw [T.barycentricCoord_orthProjPoint_one (S.points 3), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  have h2 : barycentricCoord T (T.orthProjPoint (S.points 3)) 2 = 0 := by
    rw [T.barycentricCoord_orthProjPoint_two (S.points 3), hvol8, hdelta,
      hd01, hd12, hd20, hdp0, hdp1, hdp2]
    norm_num
  have hv3 : barycentricCoord T (T.orthProjPoint (S.points 3)) = ![(1 : ℝ), 0, 0] := by
    ext m
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
  refine ⟨hv3, ?_⟩
  have hc0 : barycentricCoord T (T.orthProjPoint S.centroid) 0 = 1 / 2 := by
    rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid 3 0, congrFun hv3 0]
    norm_num
  have hc1 : barycentricCoord T (T.orthProjPoint S.centroid) 1 = 1 / 4 := by
    rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid 3 1, congrFun hv3 1]
    norm_num
  have hc2 : barycentricCoord T (T.orthProjPoint S.centroid) 2 = 1 / 4 := by
    rw [S.faceOpposite_barycentricCoord_orthProjPoint_centroid 3 2, congrFun hv3 2]
    norm_num
  ext m
  fin_cases m
  · exact hc0
  · exact hc1
  · exact hc2

end Witnesses

end Affine.Simplex
