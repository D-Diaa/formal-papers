/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# Coordinate 2-Planes and Euclidean Angle Bounds

Orthogonal projections onto and isometric lifts from coordinate 2-planes in
`EuclideanSpace ℝ (Fin n)`, together with pigeonhole existence and angle sharpness bounds between a
vector and the nearest coordinate 2-plane.

For distinct coordinate indices `i ≠ j` in `Fin n`, `Convex.coordPlaneProj n i j` projects
`x : EuclideanSpace ℝ (Fin n)` orthogonally onto `WithLp.toLp 2 ![x i, x j]` in
`EuclideanSpace ℝ (Fin 2)`, while `Convex.coordPlaneLift n i j` embeds `EuclideanSpace ℝ (Fin 2)`
isometrically onto the span of the `i`-th and `j`-th standard basis vectors. Summing
`‖coordPlaneProj n i j x‖ ^ 2` over all off-diagonal pairs `(i, j)` yields
`2 * ((n : ℝ) - 1) * ‖x‖ ^ 2`, so for every `n ≥ 2` and `x ≠ 0` there exists a coordinate 2-plane
making angle at most `Real.arccos (Real.sqrt (2 / (n : ℝ)))` with `x`. In dimensions `n ≤ 4` this
threshold is at most `π / 4`.

## Main declarations

* `Convex.coordPlaneProj`, `Convex.coordPlaneProj_def`, `Convex.coordPlaneProj_apply`,
  `Convex.coordPlaneProj_zero`, `Convex.coordPlaneProj_one`, `Convex.coordPlaneProj_eq_zero_iff`,
  `Convex.coordPlaneProj_eq_iff`: orthogonal projection onto a coordinate 2-plane.
* `Convex.coordPlaneLift`, `Convex.coordPlaneLift_def`, `Convex.coordPlaneLift_apply`,
  `Convex.coordPlaneLift_coord`, `Convex.coordPlaneLift_self_left`,
  `Convex.coordPlaneLift_self_right`, `Convex.coordPlaneLift_of_ne`: canonical linear lift from
  `EuclideanSpace ℝ (Fin 2)` to `EuclideanSpace ℝ (Fin n)`.
* `Convex.norm_sq_coordPlaneProj`, `Convex.norm_coordPlaneProj_eq_sqrt`,
  `Convex.abs_coord_le_norm_coordPlaneProj_left`,
  `Convex.abs_coord_le_norm_coordPlaneProj_right`, `Convex.norm_coordPlaneProj_le`,
  `Convex.opNorm_coordPlaneProj_le`, `Convex.opNorm_coordPlaneProj`: norm formulas and contractive
  bounds for coordinate 2-plane projections.
* `Convex.norm_sq_coordPlaneLift`, `Convex.norm_coordPlaneLift`, `Convex.isometry_coordPlaneLift`,
  `Convex.opNorm_coordPlaneLift`, `Convex.coordPlaneLift_injective`,
  `Convex.coordPlaneLift_eq_zero_iff`, `Convex.coordPlaneProj_comp_coordPlaneLift`,
  `Convex.coordPlaneProj_comp_coordPlaneLift_eq_id`, `Convex.coordPlaneProj_surjective`:
  isometry, right-inverse, and section properties for `i ≠ j`.
* `Convex.inner_coordPlaneLift_left`, `Convex.inner_coordPlaneLift_right`,
  `Convex.inner_coordPlaneLift_sub`, `Convex.norm_sq_eq_norm_sq_coordPlaneProj_add_sub`,
  `Convex.coordPlaneProj_dim_two_eq`, `Convex.coordPlaneProj_dim_two`: adjointness, orthogonal
  complementarity, Pythagorean decomposition, and dimension-two specialization.
* `Convex.cos_mul_norm_lt_norm_coordPlaneProj_iff`: equivalence between
  `Real.cos γ₀ * ‖x‖ < ‖coordPlaneProj n i j x‖` and
  `Real.arccos (‖coordPlaneProj n i j x‖ / ‖x‖) < γ₀`.
* `Convex.sum_offDiag_coordPlaneProj_norm_sq`, `Convex.exists_coordPlane_norm_sq_ge`,
  `Convex.exists_coordPlane_sqrt_div_mul_norm_le`, `Convex.exists_coordPlane_cos_mul_norm_lt`,
  `Convex.exists_coordPlane_cos_mul_norm_le`, `Convex.exists_coordPlane_angle_lt`: off-diagonal
  norm-squared identity and pigeonhole existence of a small-angle coordinate 2-plane.
* `Convex.arccos_sqrt_two_div_four`,
  `Convex.exists_coordPlane_cos_pi_div_four_mul_norm_lt_of_le_three`,
  `Convex.exists_coordPlane_cos_pi_div_four_mul_norm_le_of_le_four`: low-dimensional sufficiency
  at `γ₀ = π / 4` for `2 ≤ n ≤ 4`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Convex

/-! ### 1. Coordinate 2-plane projections and isometric lifts -/

section CoordPlanes

/-- Orthogonal projection from `EuclideanSpace ℝ (Fin n)` onto the coordinate 2-plane indexed by
`(i, j)`, sending `x` to `WithLp.toLp 2 ![x i, x j]`. -/
noncomputable def coordPlaneProj (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x i, x j]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }

/-- Definitional formula for `Convex.coordPlaneProj`. -/
theorem coordPlaneProj_def (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x = WithLp.toLp 2 ![x i, x j] := rfl

@[simp, grind =]
theorem coordPlaneProj_apply (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x = WithLp.toLp 2 ![x i, x j] := rfl

/-- First coordinate of `coordPlaneProj n i j x`. -/
theorem coordPlaneProj_zero (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x 0 = x i := rfl

/-- Second coordinate of `coordPlaneProj n i j x`. -/
theorem coordPlaneProj_one (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x 1 = x j := rfl

/-- Characterization of vanishing of `coordPlaneProj n i j x`. -/
theorem coordPlaneProj_eq_zero_iff (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x = 0 ↔ x i = 0 ∧ x j = 0 := by
  rw [coordPlaneProj_apply, WithLp.toLp_eq_zero]
  simp [funext_iff, Fin.forall_fin_two]

/-- Characterization of equality of `coordPlaneProj n i j` on two vectors. -/
theorem coordPlaneProj_eq_iff (n : ℕ) (i j : Fin n) (x x' : EuclideanSpace ℝ (Fin n)) :
    coordPlaneProj n i j x = coordPlaneProj n i j x' ↔ x i = x' i ∧ x j = x' j := by
  rw [← sub_eq_zero, ← map_sub, coordPlaneProj_eq_zero_iff, PiLp.sub_apply, PiLp.sub_apply,
    sub_eq_zero, sub_eq_zero]

/-- Canonical linear lift from `EuclideanSpace ℝ (Fin 2)` into `EuclideanSpace ℝ (Fin n)`
supported on coordinates `i` and `j`. -/
noncomputable def coordPlaneLift (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦
        WithLp.toLp 2 (fun k ↦ if k = i then y 0 else if k = j then y 1 else 0)
      map_add' := fun y z ↦ by
        ext k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · have hji : j ≠ i := hkj ▸ hki
            simp [hkj, hji]
          · simp [hki, hkj]
      map_smul' := fun c y ↦ by
        ext k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · have hji : j ≠ i := hkj ▸ hki
            simp [hkj, hji]
          · simp [hki, hkj] }

/-- Definitional formula for `Convex.coordPlaneLift`. -/
theorem coordPlaneLift_def (n : ℕ) (i j : Fin n) (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y =
      WithLp.toLp 2 (fun k ↦ if k = i then y 0 else if k = j then y 1 else 0) := rfl

@[simp, grind =]
theorem coordPlaneLift_apply (n : ℕ) (i j : Fin n) (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y =
      WithLp.toLp 2 (fun k ↦ if k = i then y 0 else if k = j then y 1 else 0) := rfl

/-- Coordinate evaluation of `coordPlaneLift n i j y` at index `k`. -/
theorem coordPlaneLift_coord (n : ℕ) (i j k : Fin n) (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y k = if k = i then y 0 else if k = j then y 1 else 0 := rfl

/-- Evaluating `coordPlaneLift n i j y` at the first coordinate `i`. -/
theorem coordPlaneLift_self_left (n : ℕ) (i j : Fin n) (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y i = y 0 := by simp

/-- Evaluating `coordPlaneLift n i j y` at the second coordinate `j` when `i ≠ j`. -/
theorem coordPlaneLift_self_right {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y j = y 1 := by simp [hij.symm]

/-- Evaluating `coordPlaneLift n i j y` outside `{i, j}`. -/
theorem coordPlaneLift_of_ne {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y k = 0 := by simp [hki, hkj]

/-- Squared Euclidean norm of `coordPlaneProj n i j x`. -/
theorem norm_sq_coordPlaneProj (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordPlaneProj n i j x‖ ^ 2 = x i ^ 2 + x j ^ 2 := by
  rw [coordPlaneProj_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Euclidean norm of `coordPlaneProj n i j x` as a square root of coordinate squares. -/
theorem norm_coordPlaneProj_eq_sqrt (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordPlaneProj n i j x‖ = Real.sqrt (x i ^ 2 + x j ^ 2) := by
  rw [← norm_sq_coordPlaneProj n i j x, Real.sqrt_sq (norm_nonneg _)]

/-- Each coordinate `|x i|` is bounded above by `‖coordPlaneProj n i j x‖`. -/
theorem abs_coord_le_norm_coordPlaneProj_left (n : ℕ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |x i| ≤ ‖coordPlaneProj n i j x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_coordPlaneProj]
  exact le_add_of_nonneg_right (sq_nonneg (x j))

/-- Each coordinate `|x j|` is bounded above by `‖coordPlaneProj n i j x‖`. -/
theorem abs_coord_le_norm_coordPlaneProj_right (n : ℕ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |x j| ≤ ‖coordPlaneProj n i j x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_coordPlaneProj]
  exact le_add_of_nonneg_left (sq_nonneg (x i))

/-- For distinct indices `i ≠ j`, the coordinate 2-plane projection is nonexpansive:
`‖coordPlaneProj n i j x‖ ≤ ‖x‖`. -/
theorem norm_coordPlaneProj_le {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordPlaneProj n i j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_coordPlaneProj n i j x,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_pair (f := fun k ↦ x k ^ 2) hij]
  exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (x k)

/-- For distinct indices `i ≠ j`, `coordPlaneProj n i j` has operator norm at most `1`. -/
theorem opNorm_coordPlaneProj_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖coordPlaneProj n i j‖ ≤ 1 :=
  (coordPlaneProj n i j).opNorm_le_bound zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_coordPlaneProj_le hij x

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j` preserves squared norms. -/
theorem norm_sq_coordPlaneLift {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖coordPlaneLift n i j y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [coordPlaneLift_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  have hsum : (∑ k : Fin n,
      (if k = i then y 0 else if k = j then y 1 else 0) ^ 2) =
      ∑ k ∈ ({i, j} : Finset (Fin n)),
        (if k = i then y 0 else if k = j then y 1 else 0) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  rw [hsum, Finset.sum_pair hij]
  simp [hij.symm]

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j` preserves norms. -/
theorem norm_coordPlaneLift {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖coordPlaneLift n i j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_coordPlaneLift hij]

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j` is an isometry into
`EuclideanSpace ℝ (Fin n)`. -/
theorem isometry_coordPlaneLift {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Isometry (coordPlaneLift n i j) :=
  AddMonoidHomClass.isometry_of_norm (coordPlaneLift n i j) (norm_coordPlaneLift hij)

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j` is injective. -/
theorem coordPlaneLift_injective {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Function.Injective (coordPlaneLift n i j) :=
  (isometry_coordPlaneLift hij).injective

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j y = 0` if and only if `y = 0`. -/
theorem coordPlaneLift_eq_zero_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneLift n i j y = 0 ↔ y = 0 :=
  map_eq_zero_iff (coordPlaneLift n i j) (coordPlaneLift_injective hij)

/-- For distinct indices `i ≠ j`, `coordPlaneProj n i j` is a left inverse to
`coordPlaneLift n i j`. -/
@[grind =]
theorem coordPlaneProj_comp_coordPlaneLift {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneProj n i j (coordPlaneLift n i j y) = y := by
  ext k
  fin_cases k
  · simp [PiLp.toLp_apply]
  · simp [PiLp.toLp_apply, hij.symm]

/-- Bundled continuous linear map form of `coordPlaneProj_comp_coordPlaneLift`. -/
@[simp]
theorem coordPlaneProj_comp_coordPlaneLift_eq_id {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (coordPlaneProj n i j).comp (coordPlaneLift n i j) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext y k
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    coordPlaneProj_comp_coordPlaneLift hij]

/-- For distinct indices `i ≠ j`, `coordPlaneProj n i j` is surjective onto
`EuclideanSpace ℝ (Fin 2)`. -/
theorem coordPlaneProj_surjective {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Function.Surjective (coordPlaneProj n i j) :=
  fun y ↦ ⟨coordPlaneLift n i j y, coordPlaneProj_comp_coordPlaneLift hij y⟩

private lemma norm_unit_e0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [PiLp.toLp_apply]

/-- For distinct indices `i ≠ j`, `coordPlaneProj n i j` has operator norm `1`. -/
theorem opNorm_coordPlaneProj {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖coordPlaneProj n i j‖ = 1 := by
  refine le_antisymm (opNorm_coordPlaneProj_le hij) ?_
  have hle := (coordPlaneProj n i j).le_opNorm (coordPlaneLift n i j (WithLp.toLp 2 ![1, 0]))
  rwa [coordPlaneProj_comp_coordPlaneLift hij, norm_coordPlaneLift hij, norm_unit_e0, mul_one]
    at hle

/-- For distinct indices `i ≠ j`, `coordPlaneLift n i j` has operator norm `1`. -/
theorem opNorm_coordPlaneLift {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖coordPlaneLift n i j‖ = 1 := by
  have hle1 : ‖coordPlaneLift n i j‖ ≤ 1 :=
    (coordPlaneLift n i j).opNorm_le_bound zero_le_one fun y ↦ by
      rw [one_mul, norm_coordPlaneLift hij]
  refine le_antisymm hle1 ?_
  have hle := (coordPlaneLift n i j).le_opNorm (WithLp.toLp 2 ![1, 0])
  rwa [norm_coordPlaneLift hij, norm_unit_e0, mul_one] at hle

/-- Adjointness relation between `coordPlaneLift n i j` and `coordPlaneProj n i j` when `i ≠ j`. -/
theorem inner_coordPlaneLift_left {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪coordPlaneLift n i j y, x⟫_ℝ = ⟪y, coordPlaneProj n i j x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hsum : (∑ k : Fin n, ⟪coordPlaneLift n i j y k, x k⟫_ℝ) =
      ∑ k ∈ ({i, j} : Finset (Fin n)), ⟪coordPlaneLift n i j y k, x k⟫_ℝ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  rw [hsum, Finset.sum_pair hij]
  simp [hij.symm]

/-- Symmetric adjointness relation `⟪x, coordPlaneLift n i j y⟫_ℝ = ⟪coordPlaneProj n i j x, y⟫_ℝ`
when `i ≠ j`. -/
theorem inner_coordPlaneLift_right {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, coordPlaneLift n i j y⟫_ℝ = ⟪coordPlaneProj n i j x, y⟫_ℝ := by
  rw [real_inner_comm, inner_coordPlaneLift_left hij, real_inner_comm]

/-- For distinct indices `i ≠ j`, the residual `x - coordPlaneLift n i j (coordPlaneProj n i j x)`
is orthogonal to the image of `coordPlaneLift n i j`. -/
theorem inner_coordPlaneLift_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪coordPlaneLift n i j y, x - coordPlaneLift n i j (coordPlaneProj n i j x)⟫_ℝ = 0 := by
  rw [inner_coordPlaneLift_left hij, map_sub, coordPlaneProj_comp_coordPlaneLift hij,
    sub_self, inner_zero_right]

/-- Pythagorean decomposition of `‖x‖ ^ 2` along the `(i, j)` coordinate 2-plane and its
orthogonal complement when `i ≠ j`. -/
theorem norm_sq_eq_norm_sq_coordPlaneProj_add_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖coordPlaneProj n i j x‖ ^ 2 +
      ‖x - coordPlaneLift n i j (coordPlaneProj n i j x)‖ ^ 2 := by
  set p : EuclideanSpace ℝ (Fin n) := coordPlaneLift n i j (coordPlaneProj n i j x)
  have horth : ⟪p, x - p⟫_ℝ = 0 := inner_coordPlaneLift_sub hij x (coordPlaneProj n i j x)
  have hpyth : ‖p + (x - p)‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [add_sub_cancel, norm_coordPlaneLift hij] at hpyth
  exact hpyth

/-- In dimension `2`, `coordPlaneProj 2 0 1` is the identity map. -/
theorem coordPlaneProj_dim_two_eq (x : EuclideanSpace ℝ (Fin 2)) :
    coordPlaneProj 2 0 1 x = x := by
  ext k; fin_cases k <;> rfl

/-- In dimension `2`, `coordPlaneProj 2 0 1` preserves norms: `‖coordPlaneProj 2 0 1 x‖ = ‖x‖`. -/
theorem coordPlaneProj_dim_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖coordPlaneProj 2 0 1 x‖ = ‖x‖ := by
  rw [coordPlaneProj_dim_two_eq]

/-- Angle characterization of `Real.cos γ₀ * ‖x‖ < ‖coordPlaneProj n i j x‖` for `i ≠ j`,
`x ≠ 0`, and `γ₀ ∈ [0, π]`. -/
theorem cos_mul_norm_lt_norm_coordPlaneProj_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {γ₀ : ℝ} (hγ0 : 0 ≤ γ₀)
    (hγpi : γ₀ ≤ Real.pi) :
    Real.cos γ₀ * ‖x‖ < ‖coordPlaneProj n i j x‖ ↔
      Real.arccos (‖coordPlaneProj n i j x‖ / ‖x‖) < γ₀ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hratio_nonneg : 0 ≤ ‖coordPlaneProj n i j x‖ / ‖x‖ :=
    div_nonneg (norm_nonneg _) hx_pos.le
  have hratio_le_one : ‖coordPlaneProj n i j x‖ / ‖x‖ ≤ 1 :=
    (div_le_one hx_pos).mpr (norm_coordPlaneProj_le hij x)
  rw [← lt_div_iff₀ hx_pos]
  nth_rw 1 [← Real.cos_arccos (by linarith) hratio_le_one]
  exact Real.strictAntiOn_cos.lt_iff_gt
    ⟨hγ0, hγpi⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

end CoordPlanes

/-! ### 2. Pigeonhole existence of a small-angle coordinate 2-plane -/

section Pigeonhole

/-- Sum of squared norms of `coordPlaneProj n i j x` over all off-diagonal pairs `(i, j)` in
`Fin n × Fin n` equals `2 * ((n : ℝ) - 1) * ‖x‖ ^ 2`. -/
theorem sum_offDiag_coordPlaneProj_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else ‖coordPlaneProj n i j x‖ ^ 2) =
    2 * ((n : ℝ) - 1) * ‖x‖ ^ 2 := by
  have hterm : ∀ i j : Fin n,
      (if i = j then (0 : ℝ) else ‖coordPlaneProj n i j x‖ ^ 2) =
      (x i ^ 2 + x j ^ 2) - (if i = j then 2 * x i ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp only [hij, ↓reduceIte, sub_zero]; exact norm_sq_coordPlaneProj n i j x
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then 2 * x i ^ 2 else (0 : ℝ)) =
      2 * ‖x‖ ^ 2 := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then 2 * x i ^ 2 else (0 : ℝ)) = 2 * x i ^ 2 :=
      fun i ↦ Fintype.sum_ite_eq i (fun _ ↦ 2 * x i ^ 2)
    simp_rw [hinner, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [hdiag]
  ring

/-- Pigeonhole lower bound: for `2 ≤ n` and any `x : EuclideanSpace ℝ (Fin n)`, there exist
distinct indices `i ≠ j` such that `(2 / (n : ℝ)) * ‖x‖ ^ 2 ≤ ‖coordPlaneProj n i j x‖ ^ 2`. -/
theorem exists_coordPlane_norm_sq_ge {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i j : Fin n, i ≠ j ∧ (2 / (n : ℝ)) * ‖x‖ ^ 2 ≤ ‖coordPlaneProj n i j x‖ ^ 2 := by
  by_contra! hlt
  set M : ℝ := (2 / (n : ℝ)) * ‖x‖ ^ 2
  let f : Fin n × Fin n → ℝ := fun p ↦
    if p.1 = p.2 then 0 else ‖coordPlaneProj n p.1 p.2 x‖ ^ 2
  let g : Fin n × Fin n → ℝ := fun p ↦ if p.1 = p.2 then 0 else M
  have hle : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p ≤ g p := by
    intro p _
    by_cases hp : p.1 = p.2
    · simp [f, g, hp]
    · simp only [f, g, hp, ↓reduceIte]; exact (hlt p.1 p.2 hp).le
  have hlt0 : ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p < g p := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_univ _, ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    simp only [f, g, h01, ↓reduceIte]; exact hlt _ _ h01
  have hsum_lt : ∑ p : Fin n × Fin n, f p < ∑ p : Fin n × Fin n, g p :=
    Finset.sum_lt_sum hle hlt0
  have hsum_f : ∑ p : Fin n × Fin n, f p = 2 * ((n : ℝ) - 1) * ‖x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; exact sum_offDiag_coordPlaneProj_norm_sq x
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_g : ∑ p : Fin n × Fin n, g p = 2 * ((n : ℝ) - 1) * ‖x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n, (∑ j : Fin n, g (i, j)) = ((n : ℝ) - 1) * M := by
      intro i
      have hsub : (∑ j : Fin n, g (i, j)) = ∑ j : Fin n, (M - if i = j then M else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [g, hij]
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Fintype.sum_ite_eq]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [M]; field_simp
  linarith

/-- Square-root form of `exists_coordPlane_norm_sq_ge`: for `2 ≤ n` and any
`x : EuclideanSpace ℝ (Fin n)`, there exist distinct indices `i ≠ j` with
`Real.sqrt (2 / (n : ℝ)) * ‖x‖ ≤ ‖coordPlaneProj n i j x‖`. -/
theorem exists_coordPlane_sqrt_div_mul_norm_le {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i j : Fin n, i ≠ j ∧ Real.sqrt (2 / (n : ℝ)) * ‖x‖ ≤ ‖coordPlaneProj n i j x‖ := by
  obtain ⟨i, j, hij, hsq⟩ := exists_coordPlane_norm_sq_ge hn x
  refine ⟨i, j, hij, ?_⟩
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

private lemma sqrt_two_div_le_one {n : ℕ} (hn : 2 ≤ n) : Real.sqrt (2 / (n : ℝ)) ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  rw [div_le_one (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast hn

private lemma cos_arccos_sqrt_two_div {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (Real.arccos (Real.sqrt (2 / (n : ℝ)))) = Real.sqrt (2 / (n : ℝ)) :=
  Real.cos_arccos (by linarith [Real.sqrt_nonneg (2 / (n : ℝ))]) (sqrt_two_div_le_one hn)

/-- For `2 ≤ n`, any threshold angle `γ₀ ∈ (Real.arccos (Real.sqrt (2 / (n : ℝ))), π / 2]`,
and any nonzero `x : EuclideanSpace ℝ (Fin n)`, there exist distinct coordinates `i ≠ j` with
`Real.cos γ₀ * ‖x‖ < ‖coordPlaneProj n i j x‖`. -/
theorem exists_coordPlane_cos_mul_norm_lt {n : ℕ} (hn : 2 ≤ n) {γ₀ : ℝ}
    (hγ_low : Real.arccos (Real.sqrt (2 / (n : ℝ))) < γ₀) (hγ_high : γ₀ ≤ Real.pi / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧ Real.cos γ₀ * ‖x‖ < ‖coordPlaneProj n i j x‖ := by
  obtain ⟨i, j, hij, hle⟩ := exists_coordPlane_sqrt_div_mul_norm_le hn x
  refine ⟨i, j, hij, ?_⟩
  have hcos_lt : Real.cos γ₀ < Real.sqrt (2 / (n : ℝ)) := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (by linarith [Real.pi_pos]) hγ_low
    rwa [cos_arccos_sqrt_two_div hn] at hlt
  exact (mul_lt_mul_of_pos_right hcos_lt (norm_pos_iff.mpr hx)).trans_le hle

/-- Non-strict version of `exists_coordPlane_cos_mul_norm_lt` valid for arbitrary
`x : EuclideanSpace ℝ (Fin n)` and `Real.arccos (Real.sqrt (2 / (n : ℝ))) ≤ γ₀ ≤ π / 2`. -/
theorem exists_coordPlane_cos_mul_norm_le {n : ℕ} (hn : 2 ≤ n) {γ₀ : ℝ}
    (hγ_low : Real.arccos (Real.sqrt (2 / (n : ℝ))) ≤ γ₀) (hγ_high : γ₀ ≤ Real.pi / 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i j : Fin n, i ≠ j ∧ Real.cos γ₀ * ‖x‖ ≤ ‖coordPlaneProj n i j x‖ := by
  obtain ⟨i, j, hij, hle⟩ := exists_coordPlane_sqrt_div_mul_norm_le hn x
  refine ⟨i, j, hij, ?_⟩
  have hcos_le : Real.cos γ₀ ≤ Real.sqrt (2 / (n : ℝ)) := by
    have hle' := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (by linarith [Real.pi_pos]) hγ_low
    rwa [cos_arccos_sqrt_two_div hn] at hle'
  exact (mul_le_mul_of_nonneg_right hcos_le (norm_nonneg x)).trans hle

/-- Angle form of `exists_coordPlane_cos_mul_norm_lt`: for `2 ≤ n`,
`Real.arccos (Real.sqrt (2 / (n : ℝ))) < γ₀ ≤ π / 2`, and `x ≠ 0`, there exist `i ≠ j` with
`Real.arccos (‖coordPlaneProj n i j x‖ / ‖x‖) < γ₀`. -/
theorem exists_coordPlane_angle_lt {n : ℕ} (hn : 2 ≤ n) {γ₀ : ℝ}
    (hγ_low : Real.arccos (Real.sqrt (2 / (n : ℝ))) < γ₀) (hγ_high : γ₀ ≤ Real.pi / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧ Real.arccos (‖coordPlaneProj n i j x‖ / ‖x‖) < γ₀ := by
  obtain ⟨i, j, hij, hlt⟩ := exists_coordPlane_cos_mul_norm_lt hn hγ_low hγ_high hx
  exact ⟨i, j, hij, (cos_mul_norm_lt_norm_coordPlaneProj_iff hij hx
    ((Real.arccos_nonneg _).trans hγ_low.le) (by linarith [Real.pi_pos])).mp hlt⟩

end Pigeonhole

/-! ### 3. Low-dimensional sufficiency at `π / 4` -/

section LowDimSufficiency

/-- Exact evaluation of the critical angle in dimension four:
`Real.arccos (Real.sqrt (2 / (4 : ℝ))) = Real.pi / 4`. -/
theorem arccos_sqrt_two_div_four :
    Real.arccos (Real.sqrt (2 / (4 : ℝ))) = Real.pi / 4 := by
  have hsqrt : Real.sqrt (2 / (4 : ℝ)) = √2 / 2 := by
    rw [show (2 / (4 : ℝ)) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt, ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- In dimensions `n = 2` and `n = 3`, every nonzero vector admits distinct coordinates `i ≠ j`
with `Real.cos (π / 4) * ‖x‖ < ‖coordPlaneProj n i j x‖`. -/
theorem exists_coordPlane_cos_pi_div_four_mul_norm_lt_of_le_three {n : ℕ} (hn2 : 2 ≤ n)
    (hn3 : n ≤ 3) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧ Real.cos (Real.pi / 4) * ‖x‖ < ‖coordPlaneProj n i j x‖ := by
  refine exists_coordPlane_cos_mul_norm_lt hn2 ?_ (by linarith [Real.pi_pos]) hx
  rw [← arccos_sqrt_two_div_four]
  have hlt : Real.sqrt (2 / (4 : ℝ)) < Real.sqrt (2 / (n : ℝ)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_lt : (n : ℝ) < 4 := by exact_mod_cast (by omega : n < 4)
    exact div_lt_div_of_pos_left zero_lt_two hn_pos hn_lt
  exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg (2 / (4 : ℝ))]) hlt
    (sqrt_two_div_le_one hn2)

/-- In dimensions `2 ≤ n ≤ 4`, every vector admits distinct coordinates `i ≠ j` with
`Real.cos (π / 4) * ‖x‖ ≤ ‖coordPlaneProj n i j x‖`. -/
theorem exists_coordPlane_cos_pi_div_four_mul_norm_le_of_le_four {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : n ≤ 4) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i j : Fin n, i ≠ j ∧ Real.cos (Real.pi / 4) * ‖x‖ ≤ ‖coordPlaneProj n i j x‖ := by
  refine exists_coordPlane_cos_mul_norm_le hn2 ?_ (by linarith [Real.pi_pos]) x
  rw [← arccos_sqrt_two_div_four]
  refine Real.arccos_le_arccos (Real.sqrt_le_sqrt ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
  exact div_le_div_of_nonneg_left zero_le_two hn_pos hn_le

end LowDimSufficiency

end Convex
