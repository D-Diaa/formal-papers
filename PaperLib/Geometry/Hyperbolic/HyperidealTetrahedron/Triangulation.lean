module

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.Realization

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hyperideal Tetrahedra: Eleven-Simplex Triangulation, Volume Additivity, and Dihedral Additivity

This module constructs the canonical eleven-simplex cone triangulation of a compactly truncated
hyperideal tetrahedron in three-dimensional hyperbolic space, establishes nondegeneracy, covering,
Lebesgue-null pairwise overlaps, and exact hyperbolic volume additivity, and proves the bilinear
Lorentzian dihedral-angle additivity identities needed for the Schläfli differential volume
formula under standard Lean axioms.

Given an admissible Lorentzian realization `u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)` of edge
lengths `ℓ : Fin 6 → ℝ`, coning from the corner `hu.corner (0 ≠ 1)` onto the five opposite faces
of `kleinPolyhedron u` — the three opposite truncated vertex triangles (`k = 0, 1, 2`) and the
two opposite hexagonal faces subdivided into four fan triangles each (`k = 3, …, 6` from corner
`c_{1,2}` on face `0`, and `k = 7, …, 10` from corner `c_{0,2}` on face `1`) — yields eleven
nondegenerate hyperbolic `3`-simplices `triSimplex hu k` whose Beltrami–Klein hulls partition
`kleinPolyhedron u` up to Lebesgue-null affine hyperplanes.

## Main declarations

* **Eleven-simplex triangulation and nondegeneracy**: `triSimplex`, `triSimplex_def`,
  `triSimplex_zero` through `triSimplex_ten`, `triSimplex_vertex_zero`,
  `isNondegenerateSimplex_triSimplex`.
* **Polyhedron decomposition and volume additivity**: `kleinSimplexHull_triSimplex_subset`,
  `kleinPolyhedron_eq_iUnion_triSimplex`, `volume_inter_triSimplex_eq_zero`,
  `polyhedronVolume_eq_sum_triSimplex`, `volume_eq_sum_triSimplex`.
* **Lorentzian dihedral-angle additivity**: `arccos_lorentzForm_add`,
  `arccos_lorentzForm_neg_add`, `arccos_lorentzForm_cycle_three`.

## References

* X. Bao and F. Bonahon, *Hyperideal polyhedra in hyperbolic 3-space*, Bull. Soc. Math. France
  130 (2002), 457–491.
* F. Luo and T. Yang, *Volume and rigidity of hyperbolic polyhedral 3-manifolds*, J. Topol. 11
  (2018), 1–29.
* J. Milnor, *The Schläfli differential equality*, in *Collected Papers*, Vol. 1, Publish or
  Perish, 1994, 281–295.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Springer, 2006.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Matrix Set MeasureTheory
open scoped InnerProductSpace Pointwise

namespace HyperidealTetrahedron

/-! ### 1. The eleven-simplex cone triangulation -/

/-- Canonical eleven-simplex cone triangulation of the truncated hyperideal tetrahedron realized
by `hu : IsAdmissibleRealization ℓ u`, coned from the corner `hu.corner (0 ≠ 1)` onto the three
opposite vertex triangles (`0, 1, 2`), the four fan triangles of hexagonal face `0` (`3, 4, 5, 6`),
and the four fan triangles of hexagonal face `1` (`7, 8, 9, 10`). -/
noncomputable def triSimplex {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    Fin 11 → Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))
  | 0 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 0),
           hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (1 : Fin 4) ≠ 3)]
  | 1 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 0),
           hu.corner (by decide : (2 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
  | 2 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (3 : Fin 4) ≠ 0),
           hu.corner (by decide : (3 : Fin 4) ≠ 1), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
  | 3 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
           hu.corner (by decide : (2 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
  | 4 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
           hu.corner (by decide : (2 : Fin 4) ≠ 3), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
  | 5 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
           hu.corner (by decide : (3 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 1)]
  | 6 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
           hu.corner (by decide : (3 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 3)]
  | 7 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
           hu.corner (by decide : (2 : Fin 4) ≠ 0), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
  | 8 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
           hu.corner (by decide : (2 : Fin 4) ≠ 3), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
  | 9 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
           hu.corner (by decide : (3 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 0)]
  | 10 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
            hu.corner (by decide : (3 : Fin 4) ≠ 0), hu.corner (by decide : (0 : Fin 4) ≠ 3)]

theorem triSimplex_def {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) :
    triSimplex hu k =
      match k with
      | 0 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 0),
               hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (1 : Fin 4) ≠ 3)]
      | 1 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 0),
               hu.corner (by decide : (2 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
      | 2 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (3 : Fin 4) ≠ 0),
               hu.corner (by decide : (3 : Fin 4) ≠ 1), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
      | 3 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
               hu.corner (by decide : (2 : Fin 4) ≠ 1), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
      | 4 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
               hu.corner (by decide : (2 : Fin 4) ≠ 3), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
      | 5 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
               hu.corner (by decide : (3 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 1)]
      | 6 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 2),
               hu.corner (by decide : (3 : Fin 4) ≠ 1), hu.corner (by decide : (1 : Fin 4) ≠ 3)]
      | 7 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
               hu.corner (by decide : (2 : Fin 4) ≠ 0), hu.corner (by decide : (2 : Fin 4) ≠ 3)]
      | 8 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
               hu.corner (by decide : (2 : Fin 4) ≠ 3), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
      | 9 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
               hu.corner (by decide : (3 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 0)]
      | 10 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner (by decide : (0 : Fin 4) ≠ 2),
                hu.corner (by decide : (3 : Fin 4) ≠ 0), hu.corner (by decide : (0 : Fin 4) ≠ 3)] :=
  by rfl

@[simp] theorem triSimplex_zero {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 0 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 0), hu.corner (by decide : (1 : Fin 4) ≠ 2),
      hu.corner (by decide : (1 : Fin 4) ≠ 3)] := by rfl

@[simp] theorem triSimplex_one {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 1 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (2 : Fin 4) ≠ 0), hu.corner (by decide : (2 : Fin 4) ≠ 1),
      hu.corner (by decide : (2 : Fin 4) ≠ 3)] := by rfl

@[simp] theorem triSimplex_two {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 2 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (3 : Fin 4) ≠ 0), hu.corner (by decide : (3 : Fin 4) ≠ 1),
      hu.corner (by decide : (3 : Fin 4) ≠ 2)] := by rfl

@[simp] theorem triSimplex_three {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 3 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (2 : Fin 4) ≠ 1),
      hu.corner (by decide : (2 : Fin 4) ≠ 3)] := by rfl

@[simp] theorem triSimplex_four {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 4 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (2 : Fin 4) ≠ 3),
      hu.corner (by decide : (3 : Fin 4) ≠ 2)] := by rfl

@[simp] theorem triSimplex_five {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 5 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 2),
      hu.corner (by decide : (3 : Fin 4) ≠ 1)] := by rfl

@[simp] theorem triSimplex_six {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 6 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 1),
      hu.corner (by decide : (1 : Fin 4) ≠ 3)] := by rfl

@[simp] theorem triSimplex_seven {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 7 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (0 : Fin 4) ≠ 2), hu.corner (by decide : (2 : Fin 4) ≠ 0),
      hu.corner (by decide : (2 : Fin 4) ≠ 3)] := by rfl

@[simp] theorem triSimplex_eight {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 8 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (0 : Fin 4) ≠ 2), hu.corner (by decide : (2 : Fin 4) ≠ 3),
      hu.corner (by decide : (3 : Fin 4) ≠ 2)] := by rfl

@[simp] theorem triSimplex_nine {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 9 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (0 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 2),
      hu.corner (by decide : (3 : Fin 4) ≠ 0)] := by rfl

@[simp] theorem triSimplex_ten {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triSimplex hu 10 = ![hu.corner (by decide : (0 : Fin 4) ≠ 1),
      hu.corner (by decide : (0 : Fin 4) ≠ 2), hu.corner (by decide : (3 : Fin 4) ≠ 0),
      hu.corner (by decide : (0 : Fin 4) ≠ 3)] := by rfl

/-- Every simplex in `triSimplex hu` shares the cone apex `hu.corner (0 ≠ 1)` at vertex `0`. -/
@[simp] theorem triSimplex_vertex_zero {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) :
    triSimplex hu k 0 = hu.corner (by decide : (0 : Fin 4) ≠ 1) := by
  fin_cases k <;> rfl

/-! ### 2. Nondegeneracy of all eleven simplices -/

private lemma one_lt_cosh_edgeLen {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {a b : Fin 4}
    (hab : a ≠ b) : 1 < Real.cosh (edgeLen ℓ a b) := by
  have hs : 0 < Real.sinh (edgeLen ℓ a b) := Real.sinh_pos_iff.mpr (edgeLen_pos hpos hab)
  nlinarith [Real.cosh_sq_sub_sinh_sq (edgeLen ℓ a b), Real.one_le_cosh (edgeLen ℓ a b)]

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by decide, pow_zero, pow_one,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, show (-1 : ℝ) ^ 3 = -1 by norm_num,
    show Fin.succ (0 : Fin 3) = 1 by decide, show Fin.succ (1 : Fin 3) = 2 by decide,
    show Fin.succ (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (0 : Fin 4) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 by decide]
  ring

private lemma linearIndependent_of_matrix_det_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v : Fin 4 → V} (hu : LinearIndependent ℝ u)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0)
    (hv : ∀ i, v i = ∑ j : Fin 4, M i j • u j) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ j : Fin 4, (Mᵀ *ᵥ g) j • u j = 0 := by
    calc ∑ j : Fin 4, (Mᵀ *ᵥ g) j • u j
        = ∑ j : Fin 4, ∑ i : Fin 4, (g i * M i j) • u j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mulVec, dotProduct, Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_apply, mul_comm]
      _ = ∑ i : Fin 4, g i • ∑ j : Fin 4, M i j • u j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      _ = ∑ i : Fin 4, g i • v i := Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
      _ = 0 := hg
  have hMg : Mᵀ *ᵥ g = 0 := funext (Fintype.linearIndependent_iff.mp hu _ hsum)
  have hunit : IsUnit Mᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [det_transpose])
  have hg0 := congrArg ((Mᵀ)⁻¹ *ᵥ ·) hMg
  rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_zero] at hg0
  exact congrFun hg0

private lemma isNondegenerateSimplex_corners {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4 → Fin 4} (hab : ∀ i, a i ≠ b i)
    (hdet : (Matrix.of fun i j : Fin 4 ↦
      (if j = a i then Real.cosh (edgeLen ℓ (a i) (b i)) else 0) +
        (if j = b i then (1 : ℝ) else 0)).det ≠ 0) :
    TauCeti.Hyperboloid.IsNondegenerateSimplex (fun i ↦ hu.corner (hab i)) := by
  let s : Fin 4 → ℝ := fun i ↦ (Real.sinh (edgeLen ℓ (a i) (b i)))⁻¹
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    (if j = a i then Real.cosh (edgeLen ℓ (a i) (b i)) else 0) + (if j = b i then (1 : ℝ) else 0)
  rw [TauCeti.Hyperboloid.isNondegenerateSimplex_iff]
  refine linearIndependent_of_matrix_det_ne_zero hu.linearIndependent (Matrix.diagonal s * A) ?_ ?_
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      inv_ne_zero (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos (hab i))).ne') hdet
  · intro i
    rw [hu.coe_corner, cornerVec_def, show (Real.sinh (edgeLen ℓ (a i) (b i)))⁻¹ = s i from rfl]
    have hrow : ∑ j : Fin 4, (Matrix.diagonal s * A) i j • u j =
        s i • ∑ j : Fin 4, A i j • u j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [diagonal_mul, smul_smul]
    rw [hrow]; congr 1
    simp only [A, Matrix.of_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul]

/-- Every simplex `triSimplex hu k` (`k : Fin 11`) is a nondegenerate hyperbolic `3`-simplex. -/
theorem isNondegenerateSimplex_triSimplex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) :
    TauCeti.Hyperboloid.IsNondegenerateSimplex (triSimplex hu k) := by
  have hc01 : 1 < Real.cosh (edgeLen ℓ 0 1) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc02 : 1 < Real.cosh (edgeLen ℓ 0 2) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc03 : 1 < Real.cosh (edgeLen ℓ 0 3) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc12 : 1 < Real.cosh (edgeLen ℓ 1 2) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc13 : 1 < Real.cosh (edgeLen ℓ 1 3) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc23 : 1 < Real.cosh (edgeLen ℓ 2 3) := one_lt_cosh_edgeLen hu.pos (by decide)
  have hcheck (a b : Fin 4 → Fin 4) (hab : ∀ i, a i ≠ b i)
      (heq : triSimplex hu k = fun i ↦ hu.corner (hab i))
      (hdet : (Matrix.of fun i j : Fin 4 ↦
        (if j = a i then Real.cosh (edgeLen ℓ (a i) (b i)) else 0) +
          (if j = b i then (1 : ℝ) else 0)).det ≠ 0) :
      TauCeti.Hyperboloid.IsNondegenerateSimplex (triSimplex hu k) := by
    rw [heq]; exact isNondegenerateSimplex_corners hu hab hdet
  fin_cases k
  · refine hcheck ![0, 1, 1, 1] ![1, 0, 2, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 1 0]; nlinarith
  · refine hcheck ![0, 2, 2, 2] ![1, 0, 1, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 2 0, edgeLen_comm ℓ 2 1]; nlinarith
  · refine hcheck ![0, 3, 3, 3] ![1, 0, 1, 2] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 3 0, edgeLen_comm ℓ 3 1]; nlinarith
  · refine hcheck ![0, 1, 2, 2] ![1, 2, 1, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]
    simp only [Fin.isValue, of_apply, cons_val_zero, ↓reduceIte, zero_ne_one, add_zero,
      cons_val_one, Fin.reduceEq, cons_val, zero_add, mul_one, zero_mul, sub_zero, mul_zero,
      one_mul, one_ne_zero, sub_self, ne_eq, mul_eq_zero, not_or, edgeLen_comm ℓ 2 1]
    exact ⟨by linarith, by nlinarith⟩
  · refine hcheck ![0, 1, 2, 3] ![1, 2, 3, 2] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]
    simp only [Fin.isValue, of_apply, cons_val_zero, ↓reduceIte, zero_ne_one, add_zero,
      cons_val_one, Fin.reduceEq, cons_val, zero_add, mul_one, zero_mul, mul_zero, sub_self,
      sub_zero, one_ne_zero, ne_eq, mul_eq_zero, not_or, edgeLen_comm ℓ 3 2]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · refine hcheck ![0, 1, 3, 3] ![1, 2, 2, 1] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]
    simp only [Fin.isValue, of_apply, cons_val_zero, ↓reduceIte, zero_ne_one, add_zero,
      cons_val_one, Fin.reduceEq, cons_val, zero_add, one_mul, mul_zero, sub_zero, zero_mul,
      mul_one, zero_sub, mul_neg, sub_neg_eq_add, neg_zero, one_ne_zero, sub_self, ne_eq,
      mul_eq_zero, not_or, edgeLen_comm ℓ 3 2, edgeLen_comm ℓ 3 1]
    exact ⟨by linarith, by nlinarith⟩
  · refine hcheck ![0, 1, 3, 1] ![1, 2, 1, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]
    simp only [Fin.isValue, of_apply, cons_val_zero, ↓reduceIte, zero_ne_one, add_zero,
      cons_val_one, Fin.reduceEq, cons_val, zero_add, mul_one, mul_zero, sub_self, one_mul,
      zero_sub, neg_sub, zero_mul, one_ne_zero, sub_zero, ne_eq, mul_eq_zero, not_or,
      edgeLen_comm ℓ 3 1]
    exact ⟨by linarith, by nlinarith⟩
  · refine hcheck ![0, 0, 2, 2] ![1, 2, 0, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 2 0]; nlinarith
  · refine hcheck ![0, 0, 2, 3] ![1, 2, 3, 2] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]
    simp only [Fin.isValue, of_apply, cons_val_zero, ↓reduceIte, zero_ne_one, add_zero,
      cons_val_one, one_ne_zero, Fin.reduceEq, cons_val, zero_add, mul_one, zero_mul, mul_zero,
      sub_self, sub_zero, one_mul, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, not_or,
      edgeLen_comm ℓ 3 2]
    exact ⟨by linarith, by nlinarith⟩
  · refine hcheck ![0, 0, 3, 3] ![1, 2, 2, 0] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 3 2, edgeLen_comm ℓ 3 0]; nlinarith
  · refine hcheck ![0, 0, 3, 0] ![1, 2, 0, 3] (fun i ↦ by fin_cases i <;> decide)
      (funext fun i ↦ by fin_cases i <;> rfl) ?_
    rw [det_fin_four]; simp [edgeLen_comm ℓ 3 0]; nlinarith

/-! ### 3. Polyhedron decomposition, null overlaps, and volume additivity -/

/-- Every simplex hull `kleinSimplexHull (triSimplex hu k)` is contained in `kleinPolyhedron u`. -/
theorem kleinSimplexHull_triSimplex_subset {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) :
    TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu k) ⊆ kleinPolyhedron u := by
  rw [TauCeti.Hyperboloid.kleinSimplexHull_def]
  refine convexHull_min ?_ (convex_kleinPolyhedron u)
  rintro _ ⟨i, rfl⟩
  fin_cases k <;> fin_cases i <;> exact kleinCoord_corner_mem_kleinPolyhedron hu (by decide)

private lemma mem_kleinSimplexHull_iff_exists_nonneg_sum
    {v : Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ TauCeti.Hyperboloid.kleinSimplexHull v ↔
      ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧
        ((1 : ℝ), x) = ∑ i : Fin 4, c i • (v i : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  constructor
  · intro hx
    rw [← TauCeti.Hyperboloid.image_projectiveMap_stdSimplexSet v] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have ht : 0 < (TauCeti.Hyperboloid.projectiveLift v y).1 :=
      TauCeti.Hyperboloid.projectiveLift_fst_pos v hy
    refine ⟨fun i ↦ (TauCeti.Hyperboloid.projectiveLift v y).1⁻¹ *
        TauCeti.Hyperboloid.baryCoord y i,
      fun i ↦ mul_nonneg (inv_nonneg.mpr ht.le)
        (TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hy i), ?_⟩
    apply Prod.ext
    · dsimp only; rw [Prod.fst_sum]
      simp only [Prod.smul_fst, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        ← TauCeti.Hyperboloid.projectiveLift_fst]
      exact (inv_mul_cancel₀ ht.ne').symm
    · dsimp only; rw [Prod.snd_sum, TauCeti.Hyperboloid.projectiveMap_def,
        TauCeti.Hyperboloid.projectiveLift_snd, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Prod.smul_snd, smul_smul]
  · rintro ⟨c, hc_nn, hx⟩
    let w : Fin 4 → ℝ := fun i ↦ c i * (v i : ℝ × EuclideanSpace ℝ (Fin 3)).1
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦
      mul_nonneg (hc_nn i) (TauCeti.Hyperboloid.time_pos (v i)).le
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      have h1 := congrArg Prod.fst hx
      dsimp only at h1; rw [Prod.fst_sum] at h1
      simpa [w, Prod.smul_fst, smul_eq_mul] using h1.symm
    have hx_comb : ∑ i : Fin 4, w i • TauCeti.Hyperboloid.kleinCoord (v i) = x := by
      have h2 := congrArg Prod.snd hx
      dsimp only at h2; rw [Prod.snd_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.Hyperboloid.kleinCoord_def, Prod.smul_snd, smul_smul]
      congr 1; dsimp only [w]
      exact mul_inv_cancel_right₀ (TauCeti.Hyperboloid.time_pos (v i)).ne' (c i)
    rw [← hx_comb, TauCeti.Hyperboloid.kleinSimplexHull_def]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun i _ ↦
      subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma eq_sum_u_of_linearIndependent
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hn : LinearIndependent ℝ u)
    (X : ℝ × EuclideanSpace ℝ (Fin 3)) :
    X = ∑ a : Fin 4, (-TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)) • u a := by
  apply (TauCeti.Hyperboloid.ambientCoordEquiv 3).injective
  have hdet := TauCeti.Hyperboloid.linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn
  have hU : IsUnit (TauCeti.Hyperboloid.normalCoordMatrix u).det := isUnit_iff_ne_zero.mpr hdet
  ext k
  rw [TauCeti.Hyperboloid.ambientCoordEquiv_apply, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.ambientCoordEquiv_apply]
  have hpair (a : Fin 4) :
      -TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a) =
        ∑ m : Fin 4, TauCeti.Hyperboloid.ambientCoord X m *
          (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹ m a := by
    rw [← TauCeti.Hyperboloid.dotProduct_lorentzDiag_mulVec,
      TauCeti.Hyperboloid.ambientCoord_dualFaceVec]
    have hmul : TauCeti.Hyperboloid.lorentzDiag 3 *ᵥ
        (fun m ↦ (TauCeti.Hyperboloid.lorentzDiag 3 *
          (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹) m a) =
        fun m ↦ (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹ m a := by
      ext m
      simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun
        (by rw [← Matrix.mul_assoc, TauCeti.Hyperboloid.lorentzDiag_mul_self, Matrix.one_mul] :
          TauCeti.Hyperboloid.lorentzDiag 3 * (TauCeti.Hyperboloid.lorentzDiag 3 *
            (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹) =
            (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹) m) a
    rw [hmul]; rfl
  simp_rw [hpair, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc TauCeti.Hyperboloid.ambientCoord X k
      = ∑ m : Fin 4, TauCeti.Hyperboloid.ambientCoord X m *
          (1 : Matrix (Fin 4) (Fin 4) ℝ) m k := by simp [Matrix.one_apply]
    _ = ∑ m : Fin 4, TauCeti.Hyperboloid.ambientCoord X m *
          ((TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹ *
            TauCeti.Hyperboloid.normalCoordMatrix u) m k := by rw [nonsing_inv_mul _ hU]
    _ = ∑ m : Fin 4, ∑ a : Fin 4, TauCeti.Hyperboloid.ambientCoord X m *
          (TauCeti.Hyperboloid.normalCoordMatrix u)⁻¹ m a *
          TauCeti.Hyperboloid.ambientCoord (u a) k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [TauCeti.Hyperboloid.normalCoordMatrix_apply, mul_assoc]

private lemma hexFace_fan_decomp {c12 c13 c23 y1 y2 y3 : ℝ}
    (hc12 : 1 < c12) (hc13 : 1 < c13) (hc23 : 1 < c23)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (ha1 : y1 ≤ c12 * y2 + c13 * y3) (ha2 : y2 ≤ c12 * y1 + c23 * y3)
    (ha3 : y3 ≤ c13 * y1 + c23 * y2) :
    (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      y1 = a * c12 + b ∧ y2 = a + b * c12 + c * c23 ∧ y3 = c) ∨
    (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      y1 = a * c12 ∧ y2 = a + b * c23 + c ∧ y3 = b + c * c23) ∨
    (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      y1 = a * c12 + c ∧ y2 = a + b ∧ y3 = b * c23 + c * c13) ∨
    (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      y1 = a * c12 + b + c * c13 ∧ y2 = a ∧ y3 = b * c13 + c) := by
  let D1 := y1 - c12 * y2 + c12 * c23 * y3
  let D2 := c23 * y1 - c12 * c23 * y2 + c12 * y3
  let D3 := c13 * y1 - c12 * c13 * y2 - y3
  have hd12 : 0 < c12 ^ 2 - 1 := by nlinarith
  have hd13 : 0 < c13 ^ 2 - 1 := by nlinarith
  have hd23 : 0 < c23 ^ 2 - 1 := by nlinarith
  have hΔ : 0 < c12 * c13 + c23 := by nlinarith
  by_cases h1 : D1 ≤ 0
  · left
    refine ⟨(c12 * y1 - y2 + c23 * y3) / (c12 ^ 2 - 1), -D1 / (c12 ^ 2 - 1), y3,
      div_nonneg (by linarith) hd12.le, div_nonneg (by linarith) hd12.le, hy3, ?_, ?_, rfl⟩
    · dsimp only [D1]; field_simp [hd12.ne']; ring
    · dsimp only [D1]; field_simp [hd12.ne']; ring
  · push Not at h1
    by_cases h2 : D2 ≤ 0
    · right; left
      have hden : 0 < c12 * (c23 ^ 2 - 1) := mul_pos (by linarith) hd23
      refine ⟨y1 / c12, -D2 / (c12 * (c23 ^ 2 - 1)), D1 / (c12 * (c23 ^ 2 - 1)),
        div_nonneg hy1 (by linarith), div_nonneg (by linarith) hden.le,
        div_nonneg h1.le hden.le, ?_, ?_, ?_⟩
      · field_simp [(show c12 ≠ 0 by linarith)]
      · dsimp only [D1, D2]; field_simp [(show c12 ≠ 0 by linarith), hd23.ne']; ring
      · dsimp only [D1, D2]; field_simp [(show c12 ≠ 0 by linarith), hd23.ne']; ring
    · push Not at h2
      by_cases h3 : D3 ≤ 0
      · right; right; left
        refine ⟨(c13 * y1 + c23 * y2 - y3) / (c12 * c13 + c23),
          -D3 / (c12 * c13 + c23), D2 / (c12 * c13 + c23),
          div_nonneg (by linarith) hΔ.le, div_nonneg (by linarith) hΔ.le,
          div_nonneg h2.le hΔ.le, ?_, ?_, ?_⟩
        · dsimp only [D2, D3]; field_simp [hΔ.ne']; ring
        · dsimp only [D2, D3]; field_simp [hΔ.ne']; ring
        · dsimp only [D2, D3]; field_simp [hΔ.ne']; ring
      · push Not at h3
        right; right; right
        refine ⟨y2, (c12 * y2 + c13 * y3 - y1) / (c13 ^ 2 - 1), D3 / (c13 ^ 2 - 1),
          hy2, div_nonneg (by linarith) hd13.le, div_nonneg h3.le hd13.le, ?_, rfl, ?_⟩
        · dsimp only [D3]; field_simp [hd13.ne']; ring
        · dsimp only [D3]; field_simp [hd13.ne']; ring

private lemma mem_kleinSimplexHull_four {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4}
    (h₀ : a₀ ≠ b₀) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₃ : a₃ ≠ b₃)
    {x : EuclideanSpace ℝ (Fin 3)} {t₀ t₁ t₂ t₃ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hx : ((1 : ℝ), x) =
      t₀ • (Real.cosh (edgeLen ℓ a₀ b₀) • u a₀ + u b₀) +
      t₁ • (Real.cosh (edgeLen ℓ a₁ b₁) • u a₁ + u b₁) +
      t₂ • (Real.cosh (edgeLen ℓ a₂ b₂) • u a₂ + u b₂) +
      t₃ • (Real.cosh (edgeLen ℓ a₃ b₃) • u a₃ + u b₃)) :
    x ∈ TauCeti.Hyperboloid.kleinSimplexHull
      ![hu.corner h₀, hu.corner h₁, hu.corner h₂, hu.corner h₃] := by
  rw [mem_kleinSimplexHull_iff_exists_nonneg_sum]
  have hs (a b : Fin 4) (hab : a ≠ b) : 0 < Real.sinh (edgeLen ℓ a b) :=
    Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hab)
  refine ⟨![t₀ * Real.sinh (edgeLen ℓ a₀ b₀), t₁ * Real.sinh (edgeLen ℓ a₁ b₁),
      t₂ * Real.sinh (edgeLen ℓ a₂ b₂), t₃ * Real.sinh (edgeLen ℓ a₃ b₃)],
    fun i ↦ by fin_cases i <;> exact mul_nonneg (by assumption) (hs _ _ (by assumption)).le, ?_⟩
  rw [Fin.sum_univ_four, hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hu.coe_corner, cornerVec_def, smul_smul,
    mul_inv_cancel_right₀ (hs a₀ b₀ h₀).ne', mul_inv_cancel_right₀ (hs a₁ b₁ h₁).ne',
    mul_inv_cancel_right₀ (hs a₂ b₂ h₂).ne', mul_inv_cancel_right₀ (hs a₃ b₃ h₃).ne']

/-- The eleven simplex hulls cover `kleinPolyhedron u` exactly. -/
theorem kleinPolyhedron_eq_iUnion_triSimplex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    kleinPolyhedron u = ⋃ k : Fin 11, TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu k) := by
  refine Subset.antisymm ?_ (iUnion_subset fun k ↦ kleinSimplexHull_triSimplex_subset hu k)
  intro x hx
  rw [mem_kleinPolyhedron] at hx
  let X : ℝ × EuclideanSpace ℝ (Fin 3) := (1, x)
  let β : Fin 4 → ℝ := fun a ↦ -TauCeti.lorentzForm X (TauCeti.Hyperboloid.dualFaceVec u a)
  let α : Fin 4 → ℝ := fun a ↦ -TauCeti.lorentzForm X (u a)
  have hα_nn (a : Fin 4) : 0 ≤ α a := by
    have h := TauCeti.Hyperboloid.mem_kleinHalfSpace.mp (hx.1 a); dsimp only [α, X]; linarith
  have hβ_nn (a : Fin 4) : 0 ≤ β a := by
    have h := TauCeti.Hyperboloid.mem_kleinHalfSpace.mp (hx.2 a)
    rw [hexNormal_def, map_smul, smul_eq_mul] at h
    have hpos : 0 < (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
        (TauCeti.Hyperboloid.dualFaceVec u a)))⁻¹ := by
      refine inv_pos.mpr (Real.sqrt_pos.mpr ?_)
      rw [TauCeti.Hyperboloid.lorentzForm_dualFaceVec_self_pos_iff hu.linearIndependent a,
        hu.normalGramMatrix_eq]
      exact cofactor_gramMatrix_diag_neg ℓ a
    dsimp only [β, X]; linarith [nonpos_of_mul_nonpos_right h hpos]
  have hX_eq : X = β 0 • u 0 + β 1 • u 1 + β 2 • u 2 + β 3 • u 3 := by
    simpa [Fin.sum_univ_four, β] using eq_sum_u_of_linearIndependent hu.linearIndependent X
  set c01 := Real.cosh (edgeLen ℓ 0 1)
  set c02 := Real.cosh (edgeLen ℓ 0 2)
  set c03 := Real.cosh (edgeLen ℓ 0 3)
  set c12 := Real.cosh (edgeLen ℓ 1 2)
  set c13 := Real.cosh (edgeLen ℓ 1 3)
  set c23 := Real.cosh (edgeLen ℓ 2 3)
  have hc01 : 1 < c01 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc02 : 1 < c02 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc03 : 1 < c03 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc12 : 1 < c12 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc13 : 1 < c13 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hc23 : 1 < c23 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hα_form (a : Fin 4) : α a = -∑ b : Fin 4, β b * gramMatrix ℓ b a := by
    dsimp only [α]; rw [hX_eq, Fin.sum_univ_four]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu.lorentzForm_eq]
  have hα0 : α 0 = c01 * β 1 + c02 * β 2 + c03 * β 3 - β 0 := by
    rw [hα_form 0, Fin.sum_univ_four, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ (by decide : (1 : Fin 4) ≠ 0),
      gramMatrix_apply_of_ne ℓ (by decide : (2 : Fin 4) ≠ 0),
      gramMatrix_apply_of_ne ℓ (by decide : (3 : Fin 4) ≠ 0),
      edgeLen_comm ℓ 1 0, edgeLen_comm ℓ 2 0, edgeLen_comm ℓ 3 0]; ring
  have hα1 : α 1 = c01 * β 0 + c12 * β 2 + c13 * β 3 - β 1 := by
    rw [hα_form 1, Fin.sum_univ_four, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 1),
      gramMatrix_apply_of_ne ℓ (by decide : (2 : Fin 4) ≠ 1),
      gramMatrix_apply_of_ne ℓ (by decide : (3 : Fin 4) ≠ 1),
      edgeLen_comm ℓ 2 1, edgeLen_comm ℓ 3 1]; ring
  have hα2 : α 2 = c02 * β 0 + c12 * β 1 + c23 * β 3 - β 2 := by
    rw [hα_form 2, Fin.sum_univ_four, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 2),
      gramMatrix_apply_of_ne ℓ (by decide : (1 : Fin 4) ≠ 2),
      gramMatrix_apply_of_ne ℓ (by decide : (3 : Fin 4) ≠ 2),
      edgeLen_comm ℓ 3 2]; ring
  have hα3 : α 3 = c03 * β 0 + c13 * β 1 + c23 * β 2 - β 3 := by
    rw [hα_form 3, Fin.sum_univ_four, gramMatrix_apply_same,
      gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 3),
      gramMatrix_apply_of_ne ℓ (by decide : (1 : Fin 4) ≠ 3),
      gramMatrix_apply_of_ne ℓ (by decide : (2 : Fin 4) ≠ 3)]; ring
  have hd1 : 0 < c01 ^ 2 - 1 := by nlinarith only [hc01]
  have hd2 : 0 < c01 * c02 + c12 := by nlinarith only [hc01, hc02, hc12]
  have hd3 : 0 < c01 * c03 + c13 := by nlinarith only [hc01, hc03, hc13]
  let r1 := α 1 / (c01 ^ 2 - 1)
  let r2 := α 2 / (c01 * c02 + c12)
  let r3 := α 3 / (c01 * c03 + c13)
  let r4 := β 0 / c01
  let r5 := β 1
  let t := min r1 (min r2 (min r3 (min r4 r5)))
  have ht_nn : 0 ≤ t := le_min (div_nonneg (hα_nn 1) hd1.le)
    (le_min (div_nonneg (hα_nn 2) hd2.le)
      (le_min (div_nonneg (hα_nn 3) hd3.le)
        (le_min (div_nonneg (hβ_nn 0) (by linarith only [hc01])) (hβ_nn 1))))
  have ht1 : t ≤ r1 := min_le_left _ _
  have ht2 : t ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ r3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ r4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht5 : t ≤ r5 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let y0 := β 0 - t * c01
  let y1 := β 1 - t
  let y2 := β 2
  let y3 := β 3
  have hy0 : 0 ≤ y0 := by
    have h := (le_div_iff₀ (by linarith only [hc01] : 0 < c01)).mp ht4
    dsimp only [y0]; linarith only [h]
  have hy1 : 0 ≤ y1 := by dsimp only [y1, r5] at ht5 ⊢; linarith only [ht5]
  have hy2 : 0 ≤ y2 := hβ_nn 2
  have hy3 : 0 ≤ y3 := hβ_nn 3
  have ha0' : y0 ≤ c01 * y1 + c02 * y2 + c03 * y3 := by
    dsimp only [y0, y1, y2, y3]; linarith only [hα_nn 0, hα0]
  have ha1' : y1 ≤ c01 * y0 + c12 * y2 + c13 * y3 := by
    have h := (le_div_iff₀ hd1).mp ht1; dsimp only [y0, y1, y2, y3]; nlinarith only [h, hα1]
  have ha2' : y2 ≤ c02 * y0 + c12 * y1 + c23 * y3 := by
    have h := (le_div_iff₀ hd2).mp ht2; dsimp only [y0, y1, y2, y3]; nlinarith only [h, hα2]
  have ha3' : y3 ≤ c03 * y0 + c13 * y1 + c23 * y2 := by
    have h := (le_div_iff₀ hd3).mp ht3; dsimp only [y0, y1, y2, y3]; nlinarith only [h, hα3]
  have hsplit : ((1 : ℝ), x) = t • (c01 • u 0 + u 1) +
      (y0 • u 0 + y1 • u 1 + y2 • u 2 + y3 • u 3) := by
    change X = _; rw [hX_eq]; dsimp only [y0, y1, y2, y3]; module
  have hcomm10 : Real.cosh (edgeLen ℓ 1 0) = c01 := by rw [edgeLen_comm]
  have hcomm20 : Real.cosh (edgeLen ℓ 2 0) = c02 := by rw [edgeLen_comm]
  have hcomm30 : Real.cosh (edgeLen ℓ 3 0) = c03 := by rw [edgeLen_comm]
  have hcomm21 : Real.cosh (edgeLen ℓ 2 1) = c12 := by rw [edgeLen_comm]
  have hcomm31 : Real.cosh (edgeLen ℓ 3 1) = c13 := by rw [edgeLen_comm]
  have hcomm32 : Real.cosh (edgeLen ℓ 3 2) = c23 := by rw [edgeLen_comm]
  have hcases : t = r1 ∨ t = r2 ∨ t = r3 ∨ t = r4 ∨ t = r5 := by
    rcases min_choice r1 (min r2 (min r3 (min r4 r5))) with h | h
    · exact Or.inl h
    · rcases min_choice r2 (min r3 (min r4 r5)) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · rcases min_choice r3 (min r4 r5) with h'' | h''
        · exact Or.inr (Or.inr (Or.inl (h.trans (h'.trans h''))))
        · rcases min_choice r4 r5 with h''' | h'''
          · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (h'.trans (h''.trans h'''))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (h'.trans (h''.trans h'''))))))
  rcases hcases with h | h | h | h | h
  · have hy1_eq : y1 = c01 * y0 + c12 * y2 + c13 * y3 := by
      have hmul : t * (c01 ^ 2 - 1) = α 1 := by
        rw [h]; dsimp only [r1]; exact div_mul_cancel₀ _ hd1.ne'
      dsimp only [y0, y1, y2, y3]; linarith only [hmul, hα1]
    refine mem_iUnion.mpr ⟨0, ?_⟩
    rw [triSimplex_zero]
    refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn hy0 hy2 hy3 ?_
    rw [hsplit, hy1_eq, hcomm10]; module
  · have hy2_eq : y2 = c02 * y0 + c12 * y1 + c23 * y3 := by
      have hmul : t * (c01 * c02 + c12) = α 2 := by
        rw [h]; dsimp only [r2]; exact div_mul_cancel₀ _ hd2.ne'
      dsimp only [y0, y1, y2, y3]; linarith only [hmul, hα2]
    refine mem_iUnion.mpr ⟨1, ?_⟩
    rw [triSimplex_one]
    refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn hy0 hy1 hy3 ?_
    rw [hsplit, hy2_eq, hcomm20, hcomm21]; module
  · have hy3_eq : y3 = c03 * y0 + c13 * y1 + c23 * y2 := by
      have hmul : t * (c01 * c03 + c13) = α 3 := by
        rw [h]; dsimp only [r3]; exact div_mul_cancel₀ _ hd3.ne'
      dsimp only [y0, y1, y2, y3]; linarith only [hmul, hα3]
    refine mem_iUnion.mpr ⟨2, ?_⟩
    rw [triSimplex_two]
    refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn hy0 hy1 hy2 ?_
    rw [hsplit, hy3_eq, hcomm30, hcomm31, hcomm32]; module
  · have hy0_eq : y0 = 0 := by
      have hmul : t * c01 = β 0 := by
        rw [h]; dsimp only [r4]; exact div_mul_cancel₀ _ (by linarith only [hc01])
      dsimp only [y0]; linarith only [hmul]
    rw [hy0_eq] at ha1' ha2' ha3' hsplit
    rcases hexFace_fan_decomp hc12 hc13 hc23 hy1 hy2 hy3 (by linarith only [ha1'])
      (by linarith only [ha2']) (by linarith only [ha3']) with
      ⟨a, b, c, ha, hb, hc, e1, e2, e3⟩ | ⟨a, b, c, ha, hb, hc, e1, e2, e3⟩ |
      ⟨a, b, c, ha, hb, hc, e1, e2, e3⟩ | ⟨a, b, c, ha, hb, hc, e1, e2, e3⟩
    · refine mem_iUnion.mpr ⟨3, ?_⟩
      rw [triSimplex_three]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e1, e2, e3, hcomm21]; module
    · refine mem_iUnion.mpr ⟨4, ?_⟩
      rw [triSimplex_four]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e1, e2, e3, hcomm32]; module
    · refine mem_iUnion.mpr ⟨5, ?_⟩
      rw [triSimplex_five]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e1, e2, e3, hcomm32, hcomm31]; module
    · refine mem_iUnion.mpr ⟨6, ?_⟩
      rw [triSimplex_six]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e1, e2, e3, hcomm31]; module
  · have hy1_eq : y1 = 0 := by dsimp only [y1, r5] at h ⊢; linarith only [h]
    rw [hy1_eq] at ha0' ha2' ha3' hsplit
    rcases hexFace_fan_decomp hc02 hc03 hc23 hy0 hy2 hy3 (by linarith only [ha0'])
      (by linarith only [ha2']) (by linarith only [ha3']) with
      ⟨a, b, c, ha, hb, hc, e0, e2, e3⟩ | ⟨a, b, c, ha, hb, hc, e0, e2, e3⟩ |
      ⟨a, b, c, ha, hb, hc, e0, e2, e3⟩ | ⟨a, b, c, ha, hb, hc, e0, e2, e3⟩
    · refine mem_iUnion.mpr ⟨7, ?_⟩
      rw [triSimplex_seven]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e0, e2, e3, hcomm20]; module
    · refine mem_iUnion.mpr ⟨8, ?_⟩
      rw [triSimplex_eight]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e0, e2, e3, hcomm32]; module
    · refine mem_iUnion.mpr ⟨9, ?_⟩
      rw [triSimplex_nine]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e0, e2, e3, hcomm32, hcomm30]; module
    · refine mem_iUnion.mpr ⟨10, ?_⟩
      rw [triSimplex_ten]
      refine mem_kleinSimplexHull_four hu _ _ _ _ ht_nn ha hb hc ?_
      rw [hsplit, e0, e2, e3, hcomm30]; module

private lemma volume_affineHyperplane_eq_zero
    (φ : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (hφ_ne : φ ≠ 0)
    (p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)))
    (hp : φ (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0) :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 3) | φ ((1 : ℝ), x) = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := φ.comp (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  have hL_ne : L ≠ 0 := by
    intro hL0
    have hfst : ∀ x : EuclideanSpace ℝ (Fin 3), φ (0, x) = 0 := fun x ↦ by
      simpa [L] using congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ ↦ f x) hL0
    have hdecomp (z : ℝ × EuclideanSpace ℝ (Fin 3)) : φ z = z.1 * φ (1, 0) := by
      have hz : z = z.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + (0, z.2) := by ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, smul_eq_mul, hfst z.2, add_zero]
    have hp1 : φ (1, 0) = 0 := by
      have h0 := hdecomp (p : ℝ × EuclideanSpace ℝ (Fin 3))
      rw [hp] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (TauCeti.Hyperboloid.time_pos p).ne'
    exact hφ_ne (LinearMap.ext fun z ↦ by rw [hdecomp z, hp1, mul_zero]; rfl)
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := fun htop ↦
    hL_ne (LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
  by_cases hne : ({x : EuclideanSpace ℝ (Fin 3) | φ ((1 : ℝ), x) = 0}).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hset : {x : EuclideanSpace ℝ (Fin 3) | φ ((1 : ℝ), x) = 0} =
        x₀ +ᵥ (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x
      simp only [mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, L,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply]
      constructor
      · intro hx
        refine ⟨x - x₀, ?_, by simp⟩
        have hsub : ((0 : ℝ), x - x₀) = ((1 : ℝ), x) - ((1 : ℝ), x₀) := by ext <;> simp
        rw [hsub, map_sub, hx, hx₀, sub_self]
      · rintro ⟨y, hy, rfl⟩
        have hadd : ((1 : ℝ), x₀ + y) = ((1 : ℝ), x₀) + ((0 : ℝ), y) := by ext <;> simp
        rw [vadd_eq_add, hadd, map_add, hx₀, hy, add_zero]
    rw [hset, measure_vadd]
    exact Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hker_ne_top
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma volume_inter_kleinSimplexHull_eq_zero_of_separating
    {v w : Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (φ : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (hφ_ne : φ ≠ 0)
    (p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)))
    (hp : φ (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hv : ∀ i : Fin 4, φ (v i : ℝ × EuclideanSpace ℝ (Fin 3)) ≤ 0)
    (hw : ∀ i : Fin 4, 0 ≤ φ (w i : ℝ × EuclideanSpace ℝ (Fin 3))) :
    MeasureTheory.volume
      (TauCeti.Hyperboloid.kleinSimplexHull v ∩ TauCeti.Hyperboloid.kleinSimplexHull w) = 0 := by
  refine measure_mono_null ?_ (volume_affineHyperplane_eq_zero φ hφ_ne p hp)
  intro x ⟨hxv, hxw⟩
  rw [mem_kleinSimplexHull_iff_exists_nonneg_sum] at hxv hxw
  rcases hxv with ⟨c, hc, hxc⟩
  rcases hxw with ⟨d, hd, hxd⟩
  have hle : φ ((1 : ℝ), x) ≤ 0 := by
    rw [hxc, map_sum]
    exact Finset.sum_nonpos fun i _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hc i) (hv i)
  have hge : 0 ≤ φ ((1 : ℝ), x) := by
    rw [hxd, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg (hd i) (hw i)
  exact le_antisymm hle hge

private noncomputable def lorentzLin (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ where
  toFun x := TauCeti.lorentzForm x w
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma lorentzLin_apply (w x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzLin w x = TauCeti.lorentzForm x w := rfl

private noncomputable def faceRatioFun {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (_hu : IsAdmissibleRealization ℓ u) :
    Fin 5 → (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ
  | 0 => (-(Real.cosh (edgeLen ℓ 0 1) ^ 2 - 1)⁻¹) • lorentzLin (u 1)
  | 1 => (-(Real.cosh (edgeLen ℓ 0 1) * Real.cosh (edgeLen ℓ 0 2) +
      Real.cosh (edgeLen ℓ 1 2))⁻¹) • lorentzLin (u 2)
  | 2 => (-(Real.cosh (edgeLen ℓ 0 1) * Real.cosh (edgeLen ℓ 0 3) +
      Real.cosh (edgeLen ℓ 1 3))⁻¹) • lorentzLin (u 3)
  | 3 => (-(Real.cosh (edgeLen ℓ 0 1))⁻¹) • lorentzLin (TauCeti.Hyperboloid.dualFaceVec u 0)
  | 4 => (-1 : ℝ) • lorentzLin (TauCeti.Hyperboloid.dualFaceVec u 1)

private def simplexFace : Fin 11 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 | 4 | 5 | 6 => 3
  | 7 | 8 | 9 | 10 => 4

private lemma faceRatioDenoms_pos {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) :
    0 < Real.cosh (edgeLen ℓ 0 1) ^ 2 - 1 ∧
      0 < Real.cosh (edgeLen ℓ 0 1) * Real.cosh (edgeLen ℓ 0 2) + Real.cosh (edgeLen ℓ 1 2) ∧
      0 < Real.cosh (edgeLen ℓ 0 1) * Real.cosh (edgeLen ℓ 0 3) + Real.cosh (edgeLen ℓ 1 3) ∧
      0 < Real.cosh (edgeLen ℓ 0 1) := by
  have h01 := one_lt_cosh_edgeLen hpos (by decide : (0 : Fin 4) ≠ 1)
  have h02 := one_lt_cosh_edgeLen hpos (by decide : (0 : Fin 4) ≠ 2)
  have h03 := one_lt_cosh_edgeLen hpos (by decide : (0 : Fin 4) ≠ 3)
  have h12 := one_lt_cosh_edgeLen hpos (by decide : (1 : Fin 4) ≠ 2)
  have h13 := one_lt_cosh_edgeLen hpos (by decide : (1 : Fin 4) ≠ 3)
  exact ⟨by nlinarith only [h01], by nlinarith only [h01, h02, h12],
    by nlinarith only [h01, h03, h13], by linarith only [h01]⟩

private lemma faceRatioFun_apply_cornerVec_nonneg {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (j : Fin 5) {a b : Fin 4} (hab : a ≠ b) :
    0 ≤ faceRatioFun hu j (hu.corner hab : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := faceRatioDenoms_pos hu.pos
  have hnorm (c : Fin 4) : TauCeti.lorentzForm (hu.corner hab : ℝ × _) (u c) ≤ 0 :=
    TauCeti.Hyperboloid.mem_hyperboloidHalfSpace.mp
      (corner_mem_hyperboloidHalfSpace_normal hu hab c)
  have hdual (c : Fin 4) :
      TauCeti.lorentzForm (hu.corner hab : ℝ × _) (TauCeti.Hyperboloid.dualFaceVec u c) ≤ 0 := by
    have h := TauCeti.Hyperboloid.mem_hyperboloidHalfSpace.mp
      (corner_mem_hyperboloidHalfSpace_hexNormal hu hab c)
    rw [hexNormal_def, map_smul, smul_eq_mul] at h
    have hpos : 0 < (Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u c)
        (TauCeti.Hyperboloid.dualFaceVec u c)))⁻¹ := by
      refine inv_pos.mpr (Real.sqrt_pos.mpr ?_)
      rw [TauCeti.Hyperboloid.lorentzForm_dualFaceVec_self_pos_iff hu.linearIndependent c,
        hu.normalGramMatrix_eq]
      exact cofactor_gramMatrix_diag_neg ℓ c
    exact nonpos_of_mul_nonpos_right h hpos
  fin_cases j
  · dsimp [faceRatioFun]; rw [lorentzLin_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hd1.le)) (hnorm 1)
  · dsimp [faceRatioFun]; rw [lorentzLin_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hd2.le)) (hnorm 2)
  · dsimp [faceRatioFun]; rw [lorentzLin_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hd3.le)) (hnorm 3)
  · dsimp [faceRatioFun]; rw [lorentzLin_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hd4.le)) (hdual 0)
  · dsimp [faceRatioFun]; rw [lorentzLin_apply]; linarith [hdual 1]

private lemma faceRatioFun_apply_apex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (j : Fin 5) :
    faceRatioFun hu j (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sinh (edgeLen ℓ 0 1))⁻¹ := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := faceRatioDenoms_pos hu.pos
  fin_cases j
  · dsimp [faceRatioFun]
    rw [lorentzLin_apply, hu.coe_corner, cornerVec_def,
      map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hu.lorentzForm_eq, hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 1),
      gramMatrix_apply_same]
    field_simp [hd1.ne']; ring
  · dsimp [faceRatioFun]
    rw [lorentzLin_apply, hu.coe_corner, cornerVec_def,
      map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hu.lorentzForm_eq, hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 2),
      gramMatrix_apply_of_ne ℓ (by decide : (1 : Fin 4) ≠ 2)]
    field_simp [hd2.ne']; ring
  · dsimp [faceRatioFun]
    rw [lorentzLin_apply, hu.coe_corner, cornerVec_def,
      map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hu.lorentzForm_eq, hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (0 : Fin 4) ≠ 3),
      gramMatrix_apply_of_ne ℓ (by decide : (1 : Fin 4) ≠ 3)]
    field_simp [hd3.ne']; ring
  · dsimp [faceRatioFun]
    rw [lorentzLin_apply, hu.coe_corner, cornerVec_def,
      map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      TauCeti.lorentzForm_comm (u 0), TauCeti.lorentzForm_comm (u 1),
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
    simp only [↓reduceIte, show (0 : Fin 4) ≠ 1 by decide]
    field_simp [hd4.ne']; ring
  · dsimp [faceRatioFun]
    rw [lorentzLin_apply, hu.coe_corner, cornerVec_def,
      map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      TauCeti.lorentzForm_comm (u 0), TauCeti.lorentzForm_comm (u 1),
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]; ring

private lemma faceRatioFun_ne {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {j₁ j₂ : Fin 5} (h : j₁ ≠ j₂) :
    faceRatioFun hu j₁ - faceRatioFun hu j₂ ≠ 0 := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := faceRatioDenoms_pos hu.pos
  have hc12 := one_lt_cosh_edgeLen hu.pos (by decide : (1 : Fin 4) ≠ 2)
  have hc13 := one_lt_cosh_edgeLen hu.pos (by decide : (1 : Fin 4) ≠ 3)
  have hc23 := one_lt_cosh_edgeLen hu.pos (by decide : (2 : Fin 4) ≠ 3)
  have f0u2 : 0 < faceRatioFun hu 0 (u 2) := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply,
      hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (2 : Fin 4) ≠ 1), edgeLen_comm ℓ 2 1]
    have := mul_pos (inv_pos.mpr hd1) (by linarith only [hc12] : 0 < Real.cosh (edgeLen ℓ 1 2))
    linarith
  have f1u2 : faceRatioFun hu 1 (u 2) < 0 := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply,
      hu.lorentzForm_eq, gramMatrix_apply_same, mul_one]
    exact neg_lt_zero.mpr (inv_pos.mpr hd2)
  have f2u2 : 0 < faceRatioFun hu 2 (u 2) := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply,
      hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (2 : Fin 4) ≠ 3)]
    have := mul_pos (inv_pos.mpr hd3) (by linarith only [hc23] : 0 < Real.cosh (edgeLen ℓ 2 3))
    linarith
  have f3u2 : faceRatioFun hu 3 (u 2) = 0 := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply, TauCeti.lorentzForm_comm,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]; simp
  have f4u2 : faceRatioFun hu 4 (u 2) = 0 := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply, TauCeti.lorentzForm_comm,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]; simp
  have f0u3 : 0 < faceRatioFun hu 0 (u 3) := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply,
      hu.lorentzForm_eq, gramMatrix_apply_of_ne ℓ (by decide : (3 : Fin 4) ≠ 1), edgeLen_comm ℓ 3 1]
    have := mul_pos (inv_pos.mpr hd1) (by linarith only [hc13] : 0 < Real.cosh (edgeLen ℓ 1 3))
    linarith
  have f2u3 : faceRatioFun hu 2 (u 3) < 0 := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply,
      hu.lorentzForm_eq, gramMatrix_apply_same, mul_one]
    exact neg_lt_zero.mpr (inv_pos.mpr hd3)
  have f3u0 : 0 < faceRatioFun hu 3 (u 0) := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply, TauCeti.lorentzForm_comm,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
    simp [inv_pos.mpr hd4]
  have f4u0 : faceRatioFun hu 4 (u 0) = 0 := by
    dsimp [faceRatioFun]; rw [lorentzLin_apply, TauCeti.lorentzForm_comm,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]; simp
  intro heq
  have eval (v : ℝ × EuclideanSpace ℝ (Fin 3)) : faceRatioFun hu j₁ v = faceRatioFun hu j₂ v :=
    sub_eq_zero.mp (by simpa using congrArg (fun f : (ℝ × _) →ₗ[ℝ] ℝ ↦ f v) heq)
  have h2 := eval (u 2)
  have h3 := eval (u 3)
  have h0 := eval (u 0)
  have h5 (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases h5 j₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases h5 j₂ with rfl | rfl | rfl | rfl | rfl <;> first
    | exact h rfl
    | linarith only [h2, f0u2, f1u2, f2u2, f3u2, f4u2]
    | linarith only [h3, f0u3, f2u3]
    | linarith only [h0, f3u0, f4u0]

private lemma faceRatioFun_apply_triSimplex_base_eq_zero {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) {i : Fin 4} (hi : i ≠ 0) :
    faceRatioFun hu (simplexFace k) (triSimplex hu k i : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
  have hdual_zero (a b c : Fin 4) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
      TauCeti.lorentzForm (cornerVec ℓ u a b) (TauCeti.Hyperboloid.dualFaceVec u c) = 0 := by
    rw [cornerVec_def, map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, TauCeti.lorentzForm_comm (u a), TauCeti.lorentzForm_comm (u b),
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent,
      TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
    simp [hca, hcb]
  fin_cases k <;> fin_cases i
  all_goals first
    | exact absurd rfl hi
    | (dsimp [faceRatioFun, simplexFace, triSimplex]
       rw [lorentzLin_apply, hu.coe_corner,
         lorentzForm_cornerVec_self_normal hu (by decide), mul_zero])
    | (dsimp [faceRatioFun, simplexFace, triSimplex]
       rw [lorentzLin_apply, hu.coe_corner,
         hdual_zero _ _ _ (by decide) (by decide) (by decide), mul_zero])

private lemma faceRatioFun_diff_le_zero_on_triSimplex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) (j : Fin 5) (i : Fin 4) :
    (faceRatioFun hu (simplexFace k) - faceRatioFun hu j)
      (triSimplex hu k i : ℝ × EuclideanSpace ℝ (Fin 3)) ≤ 0 := by
  rw [LinearMap.sub_apply]
  by_cases hi : i = 0
  · subst hi
    rw [triSimplex_vertex_zero, faceRatioFun_apply_apex, faceRatioFun_apply_apex, sub_self]
  · rw [faceRatioFun_apply_triSimplex_base_eq_zero hu k hi, zero_sub, neg_nonpos]
    fin_cases k <;> fin_cases i <;> exact faceRatioFun_apply_cornerVec_nonneg hu j (by decide)

private noncomputable def coordFun (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
  (-1 : ℝ) • lorentzLin (TauCeti.Hyperboloid.dualFaceVec u a)

private lemma coordFun_apply_corner {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (c : Fin 4) {a b : Fin 4} (hab : a ≠ b) :
    coordFun u c (hu.corner hab : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sinh (edgeLen ℓ a b))⁻¹ *
        ((if c = a then Real.cosh (edgeLen ℓ a b) else 0) + (if c = b then 1 else 0)) := by
  rw [coordFun, LinearMap.smul_apply, smul_eq_mul, lorentzLin_apply, hu.coe_corner, cornerVec_def,
    map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.lorentzForm_comm (u a), TauCeti.lorentzForm_comm (u b),
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
  split_ifs <;> ring

private lemma coordFun_apply_u {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hn : LinearIndependent ℝ u) (c a : Fin 4) :
    coordFun u c (u a) = if c = a then 1 else 0 := by
  rw [coordFun, LinearMap.smul_apply, smul_eq_mul, lorentzLin_apply, TauCeti.lorentzForm_comm,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hn]
  split_ifs <;> ring

private lemma volume_inter_hex_fan_eq_zero {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a : Fin 4} (ha2 : a ≠ 2) (ha3 : a ≠ 3)
    (yF : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ)
    (hyF_apex : yF (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0)
    (hyF_u : yF (u a) = 1)
    (hyF_corner : ∀ {i j : Fin 4} (hij : i ≠ j),
      (i = a ∨ i = 2 ∨ i = 3) → (j = a ∨ j = 2 ∨ j = 3) →
        yF (hu.corner hij : ℝ × _) = coordFun u a (hu.corner hij : ℝ × _))
    {r s : Fin 4} (hrs : r < s) :
    let T : Fin 4 → Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))
      | 0 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner ha2,
               hu.corner ha2.symm, hu.corner (by decide : (2 : Fin 4) ≠ 3)]
      | 1 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner ha2,
               hu.corner (by decide : (2 : Fin 4) ≠ 3), hu.corner (by decide : (3 : Fin 4) ≠ 2)]
      | 2 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner ha2,
               hu.corner (by decide : (3 : Fin 4) ≠ 2), hu.corner ha3.symm]
      | 3 => ![hu.corner (by decide : (0 : Fin 4) ≠ 1), hu.corner ha2,
               hu.corner ha3.symm, hu.corner ha3]
    MeasureTheory.volume
      (TauCeti.Hyperboloid.kleinSimplexHull (T r) ∩
        TauCeti.Hyperboloid.kleinSimplexHull (T s)) = 0 := by
  intro T
  set ca2 := Real.cosh (edgeLen ℓ a 2)
  set ca3 := Real.cosh (edgeLen ℓ a 3)
  set c23 := Real.cosh (edgeLen ℓ 2 3)
  have hca2 : 1 < ca2 := one_lt_cosh_edgeLen hu.pos ha2
  have hca3 : 1 < ca3 := one_lt_cosh_edgeLen hu.pos ha3
  have hc23 : 1 < c23 := one_lt_cosh_edgeLen hu.pos (by decide)
  have hs (i j : Fin 4) (hij : i ≠ j) : 0 < (Real.sinh (edgeLen ℓ i j))⁻¹ :=
    inv_pos.mpr (Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hij))
  have h2a : Real.cosh (edgeLen ℓ 2 a) = ca2 := by rw [edgeLen_comm]
  have h3a : Real.cosh (edgeLen ℓ 3 a) = ca3 := by rw [edgeLen_comm]
  have h32 : Real.cosh (edgeLen ℓ 3 2) = c23 := by rw [edgeLen_comm]
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h32ne : (3 : Fin 4) ≠ 2 := by decide
  let Φ1 := yF - ca2 • coordFun u 2 + (ca2 * c23) • coordFun u 3
  let Φ2 := c23 • yF - (ca2 * c23) • coordFun u 2 + ca2 • coordFun u 3
  let Φ3 := ca3 • yF - (ca2 * ca3) • coordFun u 2 - coordFun u 3
  have hΦ1_ne : Φ1 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun f : (ℝ × _) →ₗ[ℝ] ℝ ↦ f (u a)) h0
    simp [Φ1, hyF_u, coordFun_apply_u hu.linearIndependent, ha2.symm, ha3.symm] at h
  have hΦ2_ne : Φ2 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun f : (ℝ × _) →ₗ[ℝ] ℝ ↦ f (u a)) h0
    simp [Φ2, hyF_u, coordFun_apply_u hu.linearIndependent, ha2.symm, ha3.symm] at h
    linarith only [h, hc23]
  have hΦ3_ne : Φ3 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun f : (ℝ × _) →ₗ[ℝ] ℝ ↦ f (u a)) h0
    simp [Φ3, hyF_u, coordFun_apply_u hu.linearIndependent, ha2.symm, ha3.symm] at h
    linarith only [h, hca3]
  have hapex2 : coordFun u 2 (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
    rw [coordFun_apply_corner hu]; simp
  have hapex3 : coordFun u 3 (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
    rw [coordFun_apply_corner hu]; simp
  have hΦ1_ap : Φ1 (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_apex, hapex2, hapex3]; ring
  have hΦ2_ap : Φ2 (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_apex, hapex2, hapex3]; ring
  have hΦ3_ap : Φ3 (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
    simp only [Φ3, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_apex, hapex2, hapex3]; ring
  -- Evaluate Φ1, Φ2, Φ3 on the 6 corners of the hex face
  have hΦ1_a2 : Φ1 (hu.corner ha2 : ℝ × _) = 0 := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha2 (Or.inl rfl) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha2.symm, ha3.symm, h32ne]; ring
  have hΦ1_2a : Φ1 (hu.corner ha2.symm : ℝ × _) ≤ 0 := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha2.symm (Or.inr (Or.inl rfl)) (Or.inl rfl), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha2.symm, ha3.symm, h32ne, h2a, zero_add, add_zero, mul_zero]
    have h1 : 0 < ca2 ^ 2 - 1 := by nlinarith only [hca2]
    nlinarith only [hs 2 a ha2.symm, h1]
  have hΦ1_23 : Φ1 (hu.corner h23 : ℝ × _) = 0 := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner h23 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha3, h23, h32ne]; ring
  have hΦ1_32 : 0 ≤ Φ1 (hu.corner h32ne : ℝ × _) := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner h32ne (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha3, h23, h32ne, h32, zero_add, add_zero, mul_zero]
    have h1 : 0 < c23 ^ 2 - 1 := by nlinarith only [hc23]
    have h2 : 0 < ca2 * (c23 ^ 2 - 1) := mul_pos (by linarith only [hca2]) h1
    nlinarith only [hs 3 2 h32ne, h2]
  have hΦ1_3a : 0 ≤ Φ1 (hu.corner ha3.symm : ℝ × _) := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3.symm (Or.inr (Or.inr rfl)) (Or.inl rfl), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, h3a, zero_add, add_zero, mul_zero]
    have h1 : 0 < ca2 * c23 * ca3 + 1 := by
      have : 0 < ca2 * c23 := by nlinarith only [hca2, hc23]
      nlinarith only [this, hca3]
    nlinarith only [hs 3 a ha3.symm, h1]
  have hΦ1_a3 : 0 ≤ Φ1 (hu.corner ha3 : ℝ × _) := by
    simp only [Φ1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3 (Or.inl rfl) (Or.inr (Or.inr rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, zero_add, add_zero, mul_zero]
    have h1 : 0 < ca3 + ca2 * c23 := by nlinarith only [hca2, hca3, hc23]
    nlinarith only [hs a 3 ha3, h1]
  have hΦ2_a2 : Φ2 (hu.corner ha2 : ℝ × _) = 0 := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha2 (Or.inl rfl) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha2.symm, ha3.symm, h32ne]; ring
  have hΦ2_23 : Φ2 (hu.corner h23 : ℝ × _) ≤ 0 := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner h23 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha3, h23, h32ne, zero_add, add_zero, mul_zero]
    have h1 : 0 < c23 ^ 2 - 1 := by nlinarith only [hc23]
    have h2 : 0 < ca2 * (c23 ^ 2 - 1) := mul_pos (by linarith only [hca2]) h1
    nlinarith only [hs 2 3 h23, h2]
  have hΦ2_32 : Φ2 (hu.corner h32ne : ℝ × _) = 0 := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner h32ne (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha3, h23, h32ne, h32]; ring
  have hΦ2_3a : 0 ≤ Φ2 (hu.corner ha3.symm : ℝ × _) := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3.symm (Or.inr (Or.inr rfl)) (Or.inl rfl), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, h3a, zero_add, add_zero, mul_zero]
    have h1 : 0 < c23 + ca2 * ca3 := by nlinarith only [hca2, hca3, hc23]
    nlinarith only [hs 3 a ha3.symm, h1]
  have hΦ2_a3 : 0 ≤ Φ2 (hu.corner ha3 : ℝ × _) := by
    simp only [Φ2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3 (Or.inl rfl) (Or.inr (Or.inr rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, zero_add, add_zero, mul_zero]
    have h1 : 0 < c23 * ca3 + ca2 := by nlinarith only [hca2, hca3, hc23]
    nlinarith only [hs a 3 ha3, h1]
  have hΦ3_a2 : Φ3 (hu.corner ha2 : ℝ × _) = 0 := by
    simp only [Φ3, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha2 (Or.inl rfl) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha2.symm, ha3.symm, h32ne]; ring
  have hΦ3_32 : Φ3 (hu.corner h32ne : ℝ × _) ≤ 0 := by
    simp only [Φ3, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner h32ne (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2, ha3, h23, h32ne, h32, zero_add, add_zero, mul_zero]
    have h1 : 0 < ca2 * ca3 + c23 := by nlinarith only [hca2, hca3, hc23]
    nlinarith only [hs 3 2 h32ne, h1]
  have hΦ3_3a : Φ3 (hu.corner ha3.symm : ℝ × _) = 0 := by
    simp only [Φ3, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3.symm (Or.inr (Or.inr rfl)) (Or.inl rfl), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, h3a]; ring
  have hΦ3_a3 : 0 ≤ Φ3 (hu.corner ha3 : ℝ × _) := by
    simp only [Φ3, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hyF_corner ha3 (Or.inl rfl) (Or.inr (Or.inr rfl)), coordFun_apply_corner hu,
      ↓reduceIte, ha2.symm, ha3, ha3.symm, h23, zero_add, add_zero, mul_zero]
    have h1 : 0 < ca3 ^ 2 - 1 := by nlinarith only [hca3]
    nlinarith only [hs a 3 ha3, h1]
  fin_cases r
  · refine volume_inter_kleinSimplexHull_eq_zero_of_separating Φ1 hΦ1_ne
      (hu.corner (by decide : (0 : Fin 4) ≠ 1)) hΦ1_ap
      (fun i ↦ by fin_cases i; exacts [hΦ1_ap.le, hΦ1_a2.le, hΦ1_2a, hΦ1_23.le]) fun i ↦ by
        fin_cases s
        · exact absurd hrs (by decide)
        · fin_cases i; exacts [hΦ1_ap.ge, hΦ1_a2.ge, hΦ1_23.ge, hΦ1_32]
        · fin_cases i; exacts [hΦ1_ap.ge, hΦ1_a2.ge, hΦ1_32, hΦ1_3a]
        · fin_cases i; exacts [hΦ1_ap.ge, hΦ1_a2.ge, hΦ1_3a, hΦ1_a3]
  · refine volume_inter_kleinSimplexHull_eq_zero_of_separating Φ2 hΦ2_ne
      (hu.corner (by decide : (0 : Fin 4) ≠ 1)) hΦ2_ap
      (fun i ↦ by fin_cases i; exacts [hΦ2_ap.le, hΦ2_a2.le, hΦ2_23, hΦ2_32.le]) fun i ↦ by
        fin_cases s
        · exact absurd hrs (by decide)
        · exact absurd hrs (by decide)
        · fin_cases i; exacts [hΦ2_ap.ge, hΦ2_a2.ge, hΦ2_32.ge, hΦ2_3a]
        · fin_cases i; exacts [hΦ2_ap.ge, hΦ2_a2.ge, hΦ2_3a, hΦ2_a3]
  · refine volume_inter_kleinSimplexHull_eq_zero_of_separating Φ3 hΦ3_ne
      (hu.corner (by decide : (0 : Fin 4) ≠ 1)) hΦ3_ap
      (fun i ↦ by fin_cases i; exacts [hΦ3_ap.le, hΦ3_a2.le, hΦ3_32, hΦ3_3a.le]) fun i ↦ by
        fin_cases s
        · exact absurd hrs (by decide)
        · exact absurd hrs (by decide)
        · exact absurd hrs (by decide)
        · fin_cases i; exacts [hΦ3_ap.ge, hΦ3_a2.ge, hΦ3_3a.ge, hΦ3_a3]
  · fin_cases s <;> exact absurd hrs (by decide)

private lemma volume_inter_triSimplex_eq_zero_of_lt {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {k m : Fin 11} (hkm : k < m) :
    MeasureTheory.volume
      (TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu k) ∩
        TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu m)) = 0 := by
  by_cases hface : simplexFace k ≠ simplexFace m
  · refine volume_inter_kleinSimplexHull_eq_zero_of_separating
      (faceRatioFun hu (simplexFace k) - faceRatioFun hu (simplexFace m))
      (faceRatioFun_ne hu hface) (hu.corner (by decide : (0 : Fin 4) ≠ 1)) ?_
      (faceRatioFun_diff_le_zero_on_triSimplex hu k (simplexFace m)) ?_
    · rw [LinearMap.sub_apply, faceRatioFun_apply_apex, faceRatioFun_apply_apex, sub_self]
    · intro i
      have h := faceRatioFun_diff_le_zero_on_triSimplex hu m (simplexFace k) i
      rw [LinearMap.sub_apply] at h ⊢; linarith only [h]
  · push Not at hface
    have hc01 := one_lt_cosh_edgeLen hu.pos (by decide : (0 : Fin 4) ≠ 1)
    let y1F := coordFun u 1 - (Real.cosh (edgeLen ℓ 0 1))⁻¹ • coordFun u 0
    let y0F := coordFun u 0 - Real.cosh (edgeLen ℓ 0 1) • coordFun u 1
    have hy1F_ap : y1F (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
      simp only [y1F, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        coordFun_apply_corner hu, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (0 : Fin 4) ≠ 1 by decide, zero_add, add_zero]
      field_simp [(by linarith only [hc01] : Real.cosh (edgeLen ℓ 0 1) ≠ 0)]; ring
    have hy0F_ap : y0F (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × _) = 0 := by
      simp only [y0F, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        coordFun_apply_corner hu, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (0 : Fin 4) ≠ 1 by decide, zero_add, add_zero]; ring
    have hy1F_u : y1F (u 1) = 1 := by
      simp [y1F, coordFun_apply_u hu.linearIndependent]
    have hy0F_u : y0F (u 0) = 1 := by
      simp [y0F, coordFun_apply_u hu.linearIndependent]
    have hy1F_c : ∀ {i j : Fin 4} (hij : i ≠ j),
        (i = 1 ∨ i = 2 ∨ i = 3) → (j = 1 ∨ j = 2 ∨ j = 3) →
          y1F (hu.corner hij : ℝ × _) = coordFun u 1 (hu.corner hij : ℝ × _) := by
      intro i j hij hi hj
      have hi0 : (0 : Fin 4) ≠ i := by rcases hi with rfl | rfl | rfl <;> decide
      have hj0 : (0 : Fin 4) ≠ j := by rcases hj with rfl | rfl | rfl <;> decide
      have h0 : coordFun u 0 (hu.corner hij : ℝ × _) = 0 := by
        simp only [coordFun_apply_corner hu, hi0, hj0, ↓reduceIte, add_zero, mul_zero]
      simp only [y1F, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero,
        sub_zero]
    have hy0F_c : ∀ {i j : Fin 4} (hij : i ≠ j),
        (i = 0 ∨ i = 2 ∨ i = 3) → (j = 0 ∨ j = 2 ∨ j = 3) →
          y0F (hu.corner hij : ℝ × _) = coordFun u 0 (hu.corner hij : ℝ × _) := by
      intro i j hij hi hj
      have hi1 : (1 : Fin 4) ≠ i := by rcases hi with rfl | rfl | rfl <;> decide
      have hj1 : (1 : Fin 4) ≠ j := by rcases hj with rfl | rfl | rfl <;> decide
      have h1 : coordFun u 1 (hu.corner hij : ℝ × _) = 0 := by
        simp only [coordFun_apply_corner hu, hi1, hj1, ↓reduceIte, add_zero, mul_zero]
      simp only [y0F, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1, mul_zero,
        sub_zero]
    have hhex0 {r s : Fin 4} (hrs : r < s) :=
      volume_inter_hex_fan_eq_zero hu (a := 1) (by decide) (by decide) y1F hy1F_ap hy1F_u hy1F_c hrs
    have hhex1 {r s : Fin 4} (hrs : r < s) :=
      volume_inter_hex_fan_eq_zero hu (a := 0) (by decide) (by decide) y0F hy0F_ap hy0F_u hy0F_c hrs
    fin_cases k <;> fin_cases m
    all_goals first
      | exact absurd hkm (by decide)
      | exact absurd hface (by decide)
      | exact hhex0 (r := 0) (s := 1) (by decide)
      | exact hhex0 (r := 0) (s := 2) (by decide)
      | exact hhex0 (r := 0) (s := 3) (by decide)
      | exact hhex0 (r := 1) (s := 2) (by decide)
      | exact hhex0 (r := 1) (s := 3) (by decide)
      | exact hhex0 (r := 2) (s := 3) (by decide)
      | exact hhex1 (r := 0) (s := 1) (by decide)
      | exact hhex1 (r := 0) (s := 2) (by decide)
      | exact hhex1 (r := 0) (s := 3) (by decide)
      | exact hhex1 (r := 1) (s := 2) (by decide)
      | exact hhex1 (r := 1) (s := 3) (by decide)
      | exact hhex1 (r := 2) (s := 3) (by decide)

/-- Distinct simplices in `triSimplex hu` overlap in a set of Lebesgue measure zero. -/
theorem volume_inter_triSimplex_eq_zero {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {k m : Fin 11} (hkm : k ≠ m) :
    MeasureTheory.volume
      (TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu k) ∩
        TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu m)) = 0 := by
  rcases lt_or_gt_of_ne hkm with h | h
  · exact volume_inter_triSimplex_eq_zero_of_lt hu h
  · rw [inter_comm]; exact volume_inter_triSimplex_eq_zero_of_lt hu h

private lemma measure_biUnion_eq_sum_of_inter_null {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : ι → Set α) (hmeas : ∀ i, MeasurableSet (A i))
    (hnull : ∀ i j, i ≠ j → μ (A i ∩ A j) = 0) (s : Finset ι) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hUmeas : MeasurableSet (⋃ i ∈ s, A i) :=
      Finset.measurableSet_biUnion s fun i _ ↦ hmeas i
    have hinter : μ (A a ∩ ⋃ i ∈ s, A i) = 0 := by
      rw [inter_iUnion₂]
      refine le_antisymm ?_ bot_le
      calc μ (⋃ i ∈ s, A a ∩ A i)
          ≤ ∑ i ∈ s, μ (A a ∩ A i) := measure_biUnion_finset_le s _
        _ = 0 := Finset.sum_eq_zero fun i hi ↦ hnull a i (fun h ↦ has (h ▸ hi))
    have hadd := measure_union_add_inter (μ := μ) (A a) hUmeas
    rw [hinter, add_zero] at hadd
    rw [Finset.set_biUnion_insert, hadd, ih, Finset.sum_insert has]

/-- **Hyperbolic volume additivity** for any admissible realization: `polyhedronVolume u` equals
the sum of the eleven hyperbolic simplex volumes `simplexVolume (triSimplex hu k)`. -/
theorem polyhedronVolume_eq_sum_triSimplex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    polyhedronVolume u = ∑ k : Fin 11, TauCeti.Hyperboloid.simplexVolume (triSimplex hu k) := by
  let μ := TauCeti.Hyperboloid.kleinVolumeMeasure 3
  let A : Fin 11 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ TauCeti.Hyperboloid.kleinSimplexHull (triSimplex hu k)
  have hmeas : ∀ k, MeasurableSet (A k) := fun k ↦
    TauCeti.Hyperboloid.measurableSet_kleinSimplexHull (triSimplex hu k)
  have hnull : ∀ k m, k ≠ m → μ (A k ∩ A m) = 0 := fun k m hkm ↦ by
    rw [TauCeti.Hyperboloid.kleinVolumeMeasure_apply ((hmeas k).inter (hmeas m))]
    exact setLIntegral_measure_zero _ _ (volume_inter_triSimplex_eq_zero hu hkm)
  have hsum_enn : μ (kleinPolyhedron u) = ∑ k : Fin 11, μ (A k) := by
    rw [kleinPolyhedron_eq_iUnion_triSimplex hu,
      show (⋃ k : Fin 11, A k) = ⋃ k ∈ (Finset.univ : Finset (Fin 11)), A k by simp]
    exact measure_biUnion_eq_sum_of_inter_null μ A hmeas hnull Finset.univ
  have hfin : ∀ k ∈ (Finset.univ : Finset (Fin 11)), μ (A k) ≠ ⊤ := fun k _ ↦
    ((measure_mono (kleinSimplexHull_triSimplex_subset hu k)).trans_lt
      (kleinVolumeMeasure_kleinPolyhedron_lt_top hu)).ne
  rw [polyhedronVolume_def, Measure.real, hsum_enn, ENNReal.toReal_sum hfin]
  simp only [TauCeti.Hyperboloid.simplexVolume_def, Measure.real, μ, A]

/-- **Hyperbolic volume additivity** on `lengthSpace` via the canonical Cholesky realization. -/
theorem volume_eq_sum_triSimplex {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    volume ℓ =
      ∑ k : Fin 11,
        TauCeti.Hyperboloid.simplexVolume
          (triSimplex (isAdmissibleRealization_choleskyNormals hℓ) k) := by
  rw [volume_def]
  exact polyhedronVolume_eq_sum_triSimplex (isAdmissibleRealization_choleskyNormals hℓ)

/-! ### 4. Lorentzian dihedral-angle additivity -/

/-- **Lorentzian angle additivity**: if `u₁, u₂, m` are unit spacelike vectors with
`|lorentzForm u₁ u₂| < 1` and `m = α • u₁ + β • u₂` (`α, β > 0`), then
`arccos (lorentzForm u₁ m) + arccos (lorentzForm m u₂) = arccos (lorentzForm u₁ u₂)`. -/
theorem arccos_lorentzForm_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ m : ℝ × E} {α β : ℝ}
    (hu₁ : TauCeti.Hyperboloid.IsSpacelikeUnit u₁)
    (hu₂ : TauCeti.Hyperboloid.IsSpacelikeUnit u₂)
    (hm : TauCeti.Hyperboloid.IsSpacelikeUnit m)
    (habs : |TauCeti.lorentzForm u₁ u₂| < 1)
    (hα : 0 < α) (hβ : 0 < β) (hm_eq : m = α • u₁ + β • u₂) :
    Real.arccos (TauCeti.lorentzForm u₁ m) + Real.arccos (TauCeti.lorentzForm m u₂) =
      Real.arccos (TauCeti.lorentzForm u₁ u₂) := by
  rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff] at hu₁ hu₂ hm
  set c := TauCeti.lorentzForm u₁ u₂
  have hc_lt : -1 < c ∧ c < 1 := abs_lt.mp habs
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  set s := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1c
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c.le
  have hnorm : α ^ 2 + 2 * α * β * c + β ^ 2 = 1 := by
    have h := hm
    simp only [hm_eq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hu₁, hu₂, TauCeti.lorentzForm_comm u₂ u₁] at h
    linarith
  have hc₁ : TauCeti.lorentzForm u₁ m = α + β * c := by
    rw [hm_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu₁]; ring
  have hc₂ : TauCeti.lorentzForm m u₂ = α * c + β := by
    rw [hm_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hu₂]; ring
  have h1c₁ : 1 - (α + β * c) ^ 2 = (β * s) ^ 2 := by
    rw [mul_pow, hs_sq]; linear_combination -hnorm
  have h1c₂ : 1 - (α * c + β) ^ 2 = (α * s) ^ 2 := by
    rw [mul_pow, hs_sq]; linear_combination -hnorm
  have hc₁_mem : α + β * c ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (β * s)]
  have hc₂_mem : α * c + β ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (α * s)]
  have hsin₁ : Real.sin (Real.arccos (α + β * c)) = β * s := by
    rw [Real.sin_arccos, h1c₁, Real.sqrt_sq (mul_pos hβ hs_pos).le]
  have hsin₂ : Real.sin (Real.arccos (α * c + β)) = α * s := by
    rw [Real.sin_arccos, h1c₂, Real.sqrt_sq (mul_pos hα hs_pos).le]
  have hcos_sum : Real.cos (Real.arccos (α + β * c) + Real.arccos (α * c + β)) = c := by
    rw [Real.cos_add, Real.cos_arccos hc₁_mem.1 hc₁_mem.2, Real.cos_arccos hc₂_mem.1 hc₂_mem.2,
      hsin₁, hsin₂]
    linear_combination c * hnorm - α * β * hs_sq
  have hsin_sum : Real.sin (Real.arccos (α + β * c) + Real.arccos (α * c + β)) = s := by
    rw [Real.sin_add, Real.cos_arccos hc₁_mem.1 hc₁_mem.2, Real.cos_arccos hc₂_mem.1 hc₂_mem.2,
      hsin₁, hsin₂]
    linear_combination s * hnorm
  have hsum_nonneg : 0 ≤ Real.arccos (α + β * c) + Real.arccos (α * c + β) :=
    add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  have hsum_le_pi : Real.arccos (α + β * c) + Real.arccos (α * c + β) ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hle2pi : Real.arccos (α + β * c) + Real.arccos (α * c + β) ≤ 2 * Real.pi := by
      linarith [Real.arccos_le_pi (α + β * c), Real.arccos_le_pi (α * c + β)]
    have hsin_nonpos : Real.sin (Real.arccos (α + β * c) + Real.arccos (α * c + β)) ≤ 0 := by
      have hshift : Real.sin (Real.arccos (α + β * c) + Real.arccos (α * c + β)) =
          -Real.sin (Real.arccos (α + β * c) + Real.arccos (α * c + β) - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hshift, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith [hsin_sum, hs_pos]
  rw [hc₁, hc₂]
  conv_rhs => rw [← hcos_sum]
  rw [Real.arccos_cos hsum_nonneg hsum_le_pi]

/-- **Dihedral-angle splitting additivity**: if an internal unit normal `m = α • (-n₁) + β • n₂`
(`α, β > 0`) splits the dihedral angle between outward unit normals `n₁` and `n₂`
(`|lorentzForm n₁ n₂| < 1`), then
`arccos (-lorentzForm n₁ m) + arccos (-lorentzForm (-m) n₂) = arccos (-lorentzForm n₁ n₂)`. -/
theorem arccos_lorentzForm_neg_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n₁ n₂ m : ℝ × E} {α β : ℝ}
    (hn₁ : TauCeti.Hyperboloid.IsSpacelikeUnit n₁)
    (hn₂ : TauCeti.Hyperboloid.IsSpacelikeUnit n₂)
    (hm : TauCeti.Hyperboloid.IsSpacelikeUnit m)
    (habs : |TauCeti.lorentzForm n₁ n₂| < 1)
    (hα : 0 < α) (hβ : 0 < β) (hm_eq : m = α • (-n₁) + β • n₂) :
    Real.arccos (-TauCeti.lorentzForm n₁ m) + Real.arccos (-TauCeti.lorentzForm (-m) n₂) =
      Real.arccos (-TauCeti.lorentzForm n₁ n₂) := by
  have habs' : |TauCeti.lorentzForm (-n₁) n₂| < 1 := by
    rw [map_neg, neg_apply, abs_neg]; exact habs
  have h := arccos_lorentzForm_add (TauCeti.Hyperboloid.isSpacelikeUnit_neg_iff.mpr hn₁) hn₂ hm
    habs' hα hβ hm_eq
  simpa only [map_neg, neg_apply, neg_neg] using h

/-- **Three-normal cycle additivity**: if unit spacelike vectors `u₁, u₂, u₃` satisfy
`|lorentzForm u₁ u₂| < 1` and `α • u₁ + β • u₂ + γ • u₃ = 0` (`α, β, γ > 0`), then
`arccos (lorentzForm u₁ u₂) + arccos (lorentzForm u₂ u₃) + arccos (lorentzForm u₃ u₁) = 2 * π`. -/
theorem arccos_lorentzForm_cycle_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ u₃ : ℝ × E} {α β γ : ℝ}
    (hu₁ : TauCeti.Hyperboloid.IsSpacelikeUnit u₁)
    (hu₂ : TauCeti.Hyperboloid.IsSpacelikeUnit u₂)
    (hu₃ : TauCeti.Hyperboloid.IsSpacelikeUnit u₃)
    (h₁₂ : |TauCeti.lorentzForm u₁ u₂| < 1)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α • u₁ + β • u₂ + γ • u₃ = 0) :
    Real.arccos (TauCeti.lorentzForm u₁ u₂) + Real.arccos (TauCeti.lorentzForm u₂ u₃) +
      Real.arccos (TauCeti.lorentzForm u₃ u₁) = 2 * Real.pi := by
  have hm_eq : -u₃ = (α / γ) • u₁ + (β / γ) • u₂ := by
    have h1 : γ • u₃ = -(α • u₁ + β • u₂) := eq_neg_of_add_eq_zero_right hsum
    have h2 : γ • (-u₃) = α • u₁ + β • u₂ := by rw [smul_neg, h1, neg_neg]
    calc -u₃ = γ⁻¹ • (γ • (-u₃)) := by rw [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
      _ = γ⁻¹ • (α • u₁ + β • u₂) := by rw [h2]
      _ = (α / γ) • u₁ + (β / γ) • u₂ := by
          rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have h := arccos_lorentzForm_add hu₁ hu₂
    (TauCeti.Hyperboloid.isSpacelikeUnit_neg_iff.mpr hu₃) h₁₂
    (div_pos hα hγ) (div_pos hβ hγ) hm_eq
  rw [map_neg, map_neg, neg_apply, TauCeti.lorentzForm_comm u₁ u₃,
    TauCeti.lorentzForm_comm u₃ u₂, Real.arccos_neg, Real.arccos_neg] at h
  linarith

end HyperidealTetrahedron
