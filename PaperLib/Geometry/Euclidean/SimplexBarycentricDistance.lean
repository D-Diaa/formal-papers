module

public import PaperLib.Geometry.Euclidean.SimplexBarycentric
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barycentric Squared-Distance Identities for Euclidean Simplices

This module establishes general barycentric squared-distance identities in Euclidean affine spaces,
together with explicit six-edge specializations for tetrahedra (`Affine.Simplex ℝ P 3`).

## Main declarations

- Centroid barycentric coordinates:
  - `Affine.Simplex.barycentricCoord_centroid`
  - `Affine.Simplex.barycentricCoord_centroid_apply`
- General `n`-simplex squared-distance formulas:
  - `Affine.Simplex.dist_sq_eq_neg_sum_barycentricCoord_sub`
  - `Affine.Simplex.dist_sq_eq_sum_barycentricCoord_sub_pair`
  - `Affine.Simplex.dist_circumcenter_sq_eq_circumradius_sq_sub`
- Six-edge tetrahedral specializations:
  - `Affine.Simplex.tet_dist_sq_eq_sum_barycentricCoord_sub_pair`
  - `Affine.Simplex.tet_dist_sq_eq_neg_sum_barycentricCoord_sub`
  - `Affine.Simplex.tet_dist_circumcenter_sq_eq_circumradius_sq_sub`
  - `Affine.Simplex.tet_dist_vertex_zero_sq`
  - `Affine.Simplex.tet_dist_vertex_one_sq`
  - `Affine.Simplex.tet_dist_vertex_two_sq`
  - `Affine.Simplex.tet_dist_vertex_three_sq`
- Nondegenerate concrete witness on `EuclideanGeometry.regularTetrahedron`:
  - `Affine.Simplex.dist_vertex_zero_centroid_sq_regularTetrahedron`

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Affine.Simplex

open PaperLib.Affine.Simplex

section SimplexBarycentricDist

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- The barycentric coordinates of the centroid of an `n`-simplex are all `(n + 1 : ℝ)⁻¹`. -/
theorem barycentricCoord_centroid {n : ℕ} (s : Affine.Simplex ℝ P n) :
    barycentricCoord s s.centroid = fun _ ↦ ((n + 1 : ℝ)⁻¹) := by
  have hsum : ∑ _i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne
  have hcent : s.centroid =
      Finset.univ.affineCombination ℝ s.points (fun _ ↦ ((n + 1 : ℝ)⁻¹)) := by
    rw [Affine.Simplex.centroid, Finset.centroid_def]
    congr 1
    ext i
    simp [Finset.centroidWeights_apply, Fintype.card_fin]
  rw [hcent, barycentricCoord_affineCombination s hsum]

/-- Pointwise evaluation of `barycentricCoord_centroid`. -/
@[simp]
theorem barycentricCoord_centroid_apply {n : ℕ} (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    barycentricCoord s s.centroid i = ((n + 1 : ℝ)⁻¹) := by
  rw [s.barycentricCoord_centroid]

private lemma sum_mul_dist_sq_eq {n : ℕ} (s : Affine.Simplex ℝ P n) (O : P)
    (w : Fin (n + 1) → ℝ) :
    ∑ i, ∑ j, w i * w j * dist (s.points i) (s.points j) ^ 2 =
      2 * (∑ j, w j) * (∑ i, w i * dist O (s.points i) ^ 2) -
        2 * ‖∑ i, w i • (s.points i -ᵥ O)‖ ^ 2 := by
  have hpair : ∀ i j : Fin (n + 1),
      dist (s.points i) (s.points j) ^ 2 =
        dist O (s.points i) ^ 2 + dist O (s.points j) ^ 2 -
          2 * ⟪s.points i -ᵥ O, s.points j -ᵥ O⟫ := by
    intro i j
    have hv : s.points i -ᵥ s.points j = (s.points i -ᵥ O) - (s.points j -ᵥ O) :=
      (vsub_sub_vsub_cancel_right (s.points i) (s.points j) O).symm
    rw [dist_eq_norm_vsub V, hv, norm_sub_sq_real, ← dist_eq_norm_vsub V,
      ← dist_eq_norm_vsub V, dist_comm (s.points i) O, dist_comm (s.points j) O]
    ring
  have hinner :
      ‖∑ i, w i • (s.points i -ᵥ O)‖ ^ 2 =
        ∑ i, ∑ j, w i * w j * ⟪s.points i -ᵥ O, s.points j -ᵥ O⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hexpand :
      ∑ i, ∑ j, w i * w j * dist (s.points i) (s.points j) ^ 2 =
        (∑ i, ∑ j, w i * w j * dist O (s.points i) ^ 2) +
          (∑ i, ∑ j, w i * w j * dist O (s.points j) ^ 2) -
          2 * ∑ i, ∑ j, w i * w j * ⟪s.points i -ᵥ O, s.points j -ᵥ O⟫ := by
    simp only [hpair, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 :
      ∑ i, ∑ j, w i * w j * dist O (s.points i) ^ 2 =
        (∑ j, w j) * (∑ i, w i * dist O (s.points i) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      ∑ i, ∑ j, w i * w j * dist O (s.points j) ^ 2 =
        (∑ j, w j) * (∑ i, w i * dist O (s.points i) ^ 2) := by
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, h1, h2, hinner]
  ring

/-- Squared distance between two points in the affine span of a simplex in terms of differences
of their barycentric coordinates. -/
theorem dist_sq_eq_neg_sum_barycentricCoord_sub {n : ℕ} (s : Affine.Simplex ℝ P n) {p q : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points))
    (hq : q ∈ affineSpan ℝ (Set.range s.points)) :
    dist p q ^ 2 =
      -(1 / 2 : ℝ) * ∑ i, ∑ j,
        (barycentricCoord s p i - barycentricCoord s q i) *
          (barycentricCoord s p j - barycentricCoord s q j) *
          dist (s.points i) (s.points j) ^ 2 := by
  let O : P := s.points 0
  have hsum : ∑ i, (barycentricCoord s p i - barycentricCoord s q i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_barycentricCoord_eq_one s hp,
      sum_barycentricCoord_eq_one s hq, sub_self]
  have hv : p -ᵥ q =
      ∑ i, (barycentricCoord s p i - barycentricCoord s q i) • (s.points i -ᵥ O) :=
    s.vsub_eq_sum_sub_barycentricCoord_smul hp hq O
  have hmain := s.sum_mul_dist_sq_eq O (fun i ↦ barycentricCoord s p i - barycentricCoord s q i)
  rw [hsum, ← hv, ← dist_eq_norm_vsub V] at hmain
  linarith

/-- Squared distance from an arbitrary point `O` to a point `p` in the affine span of a simplex
expressed via barycentric coordinates of `p`. -/
theorem dist_sq_eq_sum_barycentricCoord_sub_pair {n : ℕ} (s : Affine.Simplex ℝ P n) (O : P)
    {p : P} (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist O p ^ 2 =
      ∑ i, barycentricCoord s p i * dist O (s.points i) ^ 2 -
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          barycentricCoord s p i * barycentricCoord s p j *
            dist (s.points i) (s.points j) ^ 2 := by
  have hsum : ∑ i, barycentricCoord s p i = 1 := sum_barycentricCoord_eq_one s hp
  have hv : p -ᵥ O = ∑ i, barycentricCoord s p i • (s.points i -ᵥ O) :=
    s.vsub_eq_sum_barycentricCoord_smul hp O
  have hmain := s.sum_mul_dist_sq_eq O (barycentricCoord s p)
  rw [hsum, ← hv, ← dist_eq_norm_vsub V, dist_comm p O] at hmain
  linarith

/-- Squared distance from the circumcenter of a simplex to any point in its affine span. -/
theorem dist_circumcenter_sq_eq_circumradius_sq_sub {n : ℕ} (s : Affine.Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist s.circumcenter p ^ 2 =
      s.circumradius ^ 2 -
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          barycentricCoord s p i * barycentricCoord s p j *
            dist (s.points i) (s.points j) ^ 2 := by
  have h := s.dist_sq_eq_sum_barycentricCoord_sub_pair s.circumcenter hp
  have hr : ∑ i, barycentricCoord s p i * dist s.circumcenter (s.points i) ^ 2 =
      s.circumradius ^ 2 := by
    simp_rw [s.dist_circumcenter_eq_circumradius']
    rw [← Finset.sum_mul, sum_barycentricCoord_eq_one s hp, one_mul]
  rw [hr] at h
  exact h

private lemma half_double_sum_fin4 (s : Affine.Simplex ℝ P 3) (w : Fin 4 → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
        w i * w j * dist (s.points i) (s.points j) ^ 2 =
      w 0 * w 1 * dist (s.points 0) (s.points 1) ^ 2 +
        w 0 * w 2 * dist (s.points 0) (s.points 2) ^ 2 +
        w 0 * w 3 * dist (s.points 0) (s.points 3) ^ 2 +
        w 1 * w 2 * dist (s.points 1) (s.points 2) ^ 2 +
        w 1 * w 3 * dist (s.points 1) (s.points 3) ^ 2 +
        w 2 * w 3 * dist (s.points 2) (s.points 3) ^ 2 := by
  simp only [Fin.sum_univ_four, dist_self]
  have h10 : dist (s.points 1) (s.points 0) = dist (s.points 0) (s.points 1) := dist_comm _ _
  have h20 : dist (s.points 2) (s.points 0) = dist (s.points 0) (s.points 2) := dist_comm _ _
  have h30 : dist (s.points 3) (s.points 0) = dist (s.points 0) (s.points 3) := dist_comm _ _
  have h21 : dist (s.points 2) (s.points 1) = dist (s.points 1) (s.points 2) := dist_comm _ _
  have h31 : dist (s.points 3) (s.points 1) = dist (s.points 1) (s.points 3) := dist_comm _ _
  have h32 : dist (s.points 3) (s.points 2) = dist (s.points 2) (s.points 3) := dist_comm _ _
  rw [h10, h20, h30, h21, h31, h32]
  ring

/-- Explicit 6-edge squared distance from an arbitrary point `O` to a point `p` in the affine
span of a tetrahedron. -/
theorem tet_dist_sq_eq_sum_barycentricCoord_sub_pair (s : Affine.Simplex ℝ P 3) (O : P) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist O p ^ 2 =
      barycentricCoord s p 0 * dist O (s.points 0) ^ 2 +
        barycentricCoord s p 1 * dist O (s.points 1) ^ 2 +
        barycentricCoord s p 2 * dist O (s.points 2) ^ 2 +
        barycentricCoord s p 3 * dist O (s.points 3) ^ 2 -
        (barycentricCoord s p 0 * barycentricCoord s p 1 * dist (s.points 0) (s.points 1) ^ 2 +
          barycentricCoord s p 0 * barycentricCoord s p 2 * dist (s.points 0) (s.points 2) ^ 2 +
          barycentricCoord s p 0 * barycentricCoord s p 3 * dist (s.points 0) (s.points 3) ^ 2 +
          barycentricCoord s p 1 * barycentricCoord s p 2 * dist (s.points 1) (s.points 2) ^ 2 +
          barycentricCoord s p 1 * barycentricCoord s p 3 * dist (s.points 1) (s.points 3) ^ 2 +
          barycentricCoord s p 2 * barycentricCoord s p 3 *
            dist (s.points 2) (s.points 3) ^ 2) := by
  have h := s.dist_sq_eq_sum_barycentricCoord_sub_pair O hp
  rw [Fin.sum_univ_four, s.half_double_sum_fin4 (barycentricCoord s p)] at h
  exact h

/-- Explicit 6-edge squared distance between two points in the affine span of a tetrahedron. -/
theorem tet_dist_sq_eq_neg_sum_barycentricCoord_sub (s : Affine.Simplex ℝ P 3) {p q : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points))
    (hq : q ∈ affineSpan ℝ (Set.range s.points)) :
    dist p q ^ 2 =
      -((barycentricCoord s p 0 - barycentricCoord s q 0) *
          (barycentricCoord s p 1 - barycentricCoord s q 1) * dist (s.points 0) (s.points 1) ^ 2 +
        (barycentricCoord s p 0 - barycentricCoord s q 0) *
          (barycentricCoord s p 2 - barycentricCoord s q 2) * dist (s.points 0) (s.points 2) ^ 2 +
        (barycentricCoord s p 0 - barycentricCoord s q 0) *
          (barycentricCoord s p 3 - barycentricCoord s q 3) * dist (s.points 0) (s.points 3) ^ 2 +
        (barycentricCoord s p 1 - barycentricCoord s q 1) *
          (barycentricCoord s p 2 - barycentricCoord s q 2) * dist (s.points 1) (s.points 2) ^ 2 +
        (barycentricCoord s p 1 - barycentricCoord s q 1) *
          (barycentricCoord s p 3 - barycentricCoord s q 3) * dist (s.points 1) (s.points 3) ^ 2 +
        (barycentricCoord s p 2 - barycentricCoord s q 2) *
          (barycentricCoord s p 3 - barycentricCoord s q 3) *
          dist (s.points 2) (s.points 3) ^ 2) := by
  have h := s.dist_sq_eq_neg_sum_barycentricCoord_sub hp hq
  have hhalf :=
    s.half_double_sum_fin4 (fun i ↦ barycentricCoord s p i - barycentricCoord s q i)
  linarith

/-- Explicit 6-edge squared distance from the circumcenter of a tetrahedron to any point in its
affine span. -/
theorem tet_dist_circumcenter_sq_eq_circumradius_sq_sub (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist s.circumcenter p ^ 2 =
      s.circumradius ^ 2 -
        (barycentricCoord s p 0 * barycentricCoord s p 1 * dist (s.points 0) (s.points 1) ^ 2 +
          barycentricCoord s p 0 * barycentricCoord s p 2 * dist (s.points 0) (s.points 2) ^ 2 +
          barycentricCoord s p 0 * barycentricCoord s p 3 * dist (s.points 0) (s.points 3) ^ 2 +
          barycentricCoord s p 1 * barycentricCoord s p 2 * dist (s.points 1) (s.points 2) ^ 2 +
          barycentricCoord s p 1 * barycentricCoord s p 3 * dist (s.points 1) (s.points 3) ^ 2 +
          barycentricCoord s p 2 * barycentricCoord s p 3 *
            dist (s.points 2) (s.points 3) ^ 2) := by
  have h := s.dist_circumcenter_sq_eq_circumradius_sq_sub hp
  rw [s.half_double_sum_fin4 (barycentricCoord s p)] at h
  exact h

/-- Squared distance from vertex `0` of a tetrahedron to a point in its affine span. -/
theorem tet_dist_vertex_zero_sq (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist (s.points 0) p ^ 2 =
      (1 - barycentricCoord s p 0) *
          (barycentricCoord s p 1 * dist (s.points 0) (s.points 1) ^ 2 +
            barycentricCoord s p 2 * dist (s.points 0) (s.points 2) ^ 2 +
            barycentricCoord s p 3 * dist (s.points 0) (s.points 3) ^ 2) -
        barycentricCoord s p 1 * barycentricCoord s p 2 * dist (s.points 1) (s.points 2) ^ 2 -
        barycentricCoord s p 2 * barycentricCoord s p 3 * dist (s.points 2) (s.points 3) ^ 2 -
        barycentricCoord s p 3 * barycentricCoord s p 1 * dist (s.points 1) (s.points 3) ^ 2 := by
  have h := s.tet_dist_sq_eq_sum_barycentricCoord_sub_pair (s.points 0) hp
  rw [dist_self] at h
  linarith

/-- Squared distance from vertex `1` of a tetrahedron to a point in its affine span. -/
theorem tet_dist_vertex_one_sq (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist (s.points 1) p ^ 2 =
      (1 - barycentricCoord s p 1) *
          (barycentricCoord s p 2 * dist (s.points 1) (s.points 2) ^ 2 +
            barycentricCoord s p 3 * dist (s.points 1) (s.points 3) ^ 2 +
            barycentricCoord s p 0 * dist (s.points 0) (s.points 1) ^ 2) -
        barycentricCoord s p 2 * barycentricCoord s p 3 * dist (s.points 2) (s.points 3) ^ 2 -
        barycentricCoord s p 3 * barycentricCoord s p 0 * dist (s.points 0) (s.points 3) ^ 2 -
        barycentricCoord s p 0 * barycentricCoord s p 2 * dist (s.points 0) (s.points 2) ^ 2 := by
  have h := s.tet_dist_sq_eq_sum_barycentricCoord_sub_pair (s.points 1) hp
  rw [dist_self, dist_comm (s.points 1) (s.points 0)] at h
  linarith

/-- Squared distance from vertex `2` of a tetrahedron to a point in its affine span. -/
theorem tet_dist_vertex_two_sq (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist (s.points 2) p ^ 2 =
      (1 - barycentricCoord s p 2) *
          (barycentricCoord s p 3 * dist (s.points 2) (s.points 3) ^ 2 +
            barycentricCoord s p 0 * dist (s.points 0) (s.points 2) ^ 2 +
            barycentricCoord s p 1 * dist (s.points 1) (s.points 2) ^ 2) -
        barycentricCoord s p 3 * barycentricCoord s p 0 * dist (s.points 0) (s.points 3) ^ 2 -
        barycentricCoord s p 0 * barycentricCoord s p 1 * dist (s.points 0) (s.points 1) ^ 2 -
        barycentricCoord s p 1 * barycentricCoord s p 3 * dist (s.points 1) (s.points 3) ^ 2 := by
  have h := s.tet_dist_sq_eq_sum_barycentricCoord_sub_pair (s.points 2) hp
  rw [dist_self, dist_comm (s.points 2) (s.points 0), dist_comm (s.points 2) (s.points 1)] at h
  linarith

/-- Squared distance from vertex `3` of a tetrahedron to a point in its affine span. -/
theorem tet_dist_vertex_three_sq (s : Affine.Simplex ℝ P 3) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    dist (s.points 3) p ^ 2 =
      (1 - barycentricCoord s p 3) *
          (barycentricCoord s p 0 * dist (s.points 0) (s.points 3) ^ 2 +
            barycentricCoord s p 1 * dist (s.points 1) (s.points 3) ^ 2 +
            barycentricCoord s p 2 * dist (s.points 2) (s.points 3) ^ 2) -
        barycentricCoord s p 0 * barycentricCoord s p 1 * dist (s.points 0) (s.points 1) ^ 2 -
        barycentricCoord s p 1 * barycentricCoord s p 2 * dist (s.points 1) (s.points 2) ^ 2 -
        barycentricCoord s p 2 * barycentricCoord s p 0 * dist (s.points 0) (s.points 2) ^ 2 := by
  have h := s.tet_dist_sq_eq_sum_barycentricCoord_sub_pair (s.points 3) hp
  rw [dist_self, dist_comm (s.points 3) (s.points 0), dist_comm (s.points 3) (s.points 1),
    dist_comm (s.points 3) (s.points 2)] at h
  linarith

private lemma dist_sq_euclidean3 (a b : Fin 3 → ℝ) :
    dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma dist_regularTetrahedron_sq {i j : Fin 4} (hij : i ≠ j) :
    dist (EuclideanGeometry.regularTetrahedron.points i)
        (EuclideanGeometry.regularTetrahedron.points j) ^ 2 = 8 := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = 8
    rw [dist_sq_euclidean3]
    norm_num

/-- On `EuclideanGeometry.regularTetrahedron`, the squared distance from vertex `0` to the
centroid equals $3$. -/
theorem dist_vertex_zero_centroid_sq_regularTetrahedron :
    dist (EuclideanGeometry.regularTetrahedron.points 0)
      EuclideanGeometry.regularTetrahedron.centroid ^ 2 = 3 := by
  have hcent : EuclideanGeometry.regularTetrahedron.centroid ∈
      affineSpan ℝ (Set.range EuclideanGeometry.regularTetrahedron.points) := by
    rw [Affine.Simplex.centroid]
    exact centroid_mem_affineSpan_of_card_eq_add_one ℝ
      EuclideanGeometry.regularTetrahedron.points (Fintype.card_fin 4)
  have h := EuclideanGeometry.regularTetrahedron.tet_dist_vertex_zero_sq hcent
  simp only [barycentricCoord_centroid_apply] at h
  rw [h, dist_regularTetrahedron_sq (by decide), dist_regularTetrahedron_sq (by decide),
    dist_regularTetrahedron_sq (by decide), dist_regularTetrahedron_sq (by decide),
    dist_regularTetrahedron_sq (by decide), dist_regularTetrahedron_sq (by decide)]
  norm_num

end SimplexBarycentricDist

end Affine.Simplex
