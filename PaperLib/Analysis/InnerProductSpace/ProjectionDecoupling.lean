module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Projection Decoupling, Projection Covariance, and Enhanced Richard--Buzano Inequalities

Orthogonal projection decoupling functional, $2 \times 2$ Lagrange--Dragomir determinant matrix,
projection covariance and variance, enhanced Richard--Buzano--Walker inequalities on real inner
product spaces, one-dimensional unit-vector specializations, and planar witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PaperLib.InnerProductSpace.decouplingVec`, `PaperLib.InnerProductSpace.decouplingFun`,
  `PaperLib.InnerProductSpace.decouplingMatrix`: the Euclidean projection-norm pair
  `(‖V.starProjection x‖, ‖Vᗮ.starProjection x‖)` in `EuclideanSpace ℝ (Fin 2)`, the symmetric
  decoupling functional `decouplingFun V x y = ⟪decouplingVec V x, decouplingVec V y⟫_ℝ`, and the
  associated $2 \times 2$ matrix `decouplingMatrix V x y`, with API lemmas `decouplingVec_def`,
  `decouplingVec_apply_zero`, `decouplingVec_apply_one`, `decouplingVec_zero`, `decouplingVec_neg`,
  `decouplingVec_smul`, `norm_decouplingVec`, `decouplingVec_eq_zero_iff`,
  `decouplingVec_reflection`, `decouplingFun_def`, `decouplingFun_eq_add`,
  `decouplingFun_zero_left`, `decouplingFun_zero_right`, `decouplingFun_neg_left`,
  `decouplingFun_neg_right`, `decouplingMatrix_def`, `decouplingMatrix_apply`, and
  `det_decouplingMatrix`.
* Algebraic, subadditive, projection, reflection, Cauchy--Schwarz refinement, and Dragomir
  determinantal identities: `PaperLib.InnerProductSpace.decouplingFun_self`,
  `PaperLib.InnerProductSpace.decouplingFun_orthogonal`,
  `PaperLib.InnerProductSpace.decouplingFun_nonneg`,
  `PaperLib.InnerProductSpace.decouplingFun_comm`,
  `PaperLib.InnerProductSpace.decouplingFun_smul_left`,
  `PaperLib.InnerProductSpace.decouplingFun_smul_right`,
  `PaperLib.InnerProductSpace.decouplingFun_smul_smul`,
  `PaperLib.InnerProductSpace.decouplingFun_add_le`,
  `PaperLib.InnerProductSpace.decouplingFun_add_right_le`,
  `PaperLib.InnerProductSpace.decouplingFun_starProjection_left`,
  `PaperLib.InnerProductSpace.decouplingFun_starProjection_right`,
  `PaperLib.InnerProductSpace.decouplingFun_orthogonal_starProjection_left`,
  `PaperLib.InnerProductSpace.decouplingFun_orthogonal_starProjection_right`,
  `PaperLib.InnerProductSpace.decouplingFun_reflection_left`,
  `PaperLib.InnerProductSpace.decouplingFun_reflection_right`,
  `PaperLib.InnerProductSpace.decouplingFun_eq_zero_of_mem_of_mem_orthogonal`,
  `PaperLib.InnerProductSpace.inner_eq_inner_starProjection_add`,
  `PaperLib.InnerProductSpace.abs_inner_le_decouplingFun`,
  `PaperLib.InnerProductSpace.decouplingFun_self_mul_sub_sq`,
  `PaperLib.InnerProductSpace.decouplingFun_le_norm_mul_norm`,
  `PaperLib.InnerProductSpace.det_decouplingMatrix_sq_le`, and
  `PaperLib.InnerProductSpace.abs_inner_sq_add_det_decouplingMatrix_sq_le`.
* Projection covariance and variance: `PaperLib.InnerProductSpace.projCov`,
  `PaperLib.InnerProductSpace.projCovBilin`, `PaperLib.InnerProductSpace.projVar`, with
  `projCov_def`, `projCov_eq_inner_orthogonal`, `projCov_eq_sub`, `projCov_eq_sub_right`,
  `projCov_eq_sub_starProjection`, `projCov_comm`, `projCov_add_left`, `projCov_add_right`,
  `projCov_smul_left`, `projCov_smul_right`, `projCov_zero_left`, `projCov_zero_right`,
  `projCovBilin_def`, `projCovBilin_apply`, `isSymm_projCovBilin`, `projVar_def`,
  `projVar_eq_norm_sq_sub`, `projVar_eq_orthogonal_norm_sq`, `projVar_nonneg`, `projVar_zero`,
  `projVar_neg`, `projVar_smul`, `projVar_le_norm_sq`, and `projVar_eq_zero_iff`.
* Enhanced subspace Richard, Buzano, and decoupling bounds:
  `PaperLib.InnerProductSpace.abs_projCov_le`, `PaperLib.InnerProductSpace.projCov_sq_le`,
  `PaperLib.InnerProductSpace.two_mul_inner_starProjection_sub_eq`,
  `PaperLib.InnerProductSpace.abs_two_mul_inner_starProjection_sub_le`,
  `PaperLib.InnerProductSpace.two_mul_abs_inner_starProjection_le`,
  `PaperLib.InnerProductSpace.abs_inner_le_add_abs_inner_starProjection`,
  `PaperLib.InnerProductSpace.abs_inner_starProjection_le`,
  `PaperLib.InnerProductSpace.abs_two_mul_inner_starProjection_sub_le_norm`, and
  `PaperLib.InnerProductSpace.two_mul_abs_inner_starProjection_le_norm`.
* Unit-vector specializations: `PaperLib.InnerProductSpace.starProjection_span_singleton_unit`,
  `PaperLib.InnerProductSpace.projCov_span_singleton_unit`,
  `PaperLib.InnerProductSpace.two_mul_abs_inner_mul_inner_le`,
  `PaperLib.InnerProductSpace.abs_two_mul_inner_mul_inner_sub_le`,
  `PaperLib.InnerProductSpace.abs_inner_le_decouplingFun_span_singleton`,
  `PaperLib.InnerProductSpace.norm_orthogonal_starProjection_span_singleton_unit`, and
  `PaperLib.InnerProductSpace.abs_inner_le_sqrt_sub_sq_mul_sqrt_sub_sq`.
* Planar sharpness and non-proportionality witnesses (`example`s on `EuclideanSpace ℝ (Fin 2)`):
  strict separation `|⟪x, y⟫_ℝ| < decouplingFun V x y < ‖x‖ * ‖y‖`, lower equality with strict
  upper Cauchy--Schwarz improvement, and vanishing `(decouplingMatrix V x y).det` for linearly
  independent vectors.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.InnerProductSpace

section DecouplingDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two-dimensional Euclidean vector `(‖V.starProjection x‖, ‖Vᗮ.starProjection x‖)` in
`EuclideanSpace ℝ (Fin 2)` recording the orthogonal component norms of `x` relative to `V`. -/
@[expose] noncomputable def decouplingVec (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x : H) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![‖V.starProjection x‖, ‖Vᗮ.starProjection x‖]

/-- Definitional formula for `PaperLib.InnerProductSpace.decouplingVec`. -/
theorem decouplingVec_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingVec V x = WithLp.toLp 2 ![‖V.starProjection x‖, ‖Vᗮ.starProjection x‖] :=
  rfl

/-- Zeroth coordinate of `decouplingVec V x`, equal to `‖V.starProjection x‖`. -/
@[simp, grind =]
theorem decouplingVec_apply_zero (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingVec V x 0 = ‖V.starProjection x‖ :=
  rfl

/-- First coordinate of `decouplingVec V x`, equal to `‖Vᗮ.starProjection x‖`. -/
@[simp, grind =]
theorem decouplingVec_apply_one (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingVec V x 1 = ‖Vᗮ.starProjection x‖ :=
  rfl

/-- The decoupling vector of `0` is `0`. -/
@[simp]
theorem decouplingVec_zero (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    decouplingVec V 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Negating the input vector preserves `decouplingVec V x`. -/
@[simp]
theorem decouplingVec_neg (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingVec V (-x) = decouplingVec V x := by
  ext i
  fin_cases i
  · rw [Fin.zero_eta, decouplingVec_apply_zero, decouplingVec_apply_zero, map_neg, norm_neg]
  · rw [Fin.mk_one, decouplingVec_apply_one, decouplingVec_apply_one, map_neg, norm_neg]

/-- Scaling `x` by `c : ℝ` scales `decouplingVec V x` by `|c|`. -/
@[simp]
theorem decouplingVec_smul (V : Submodule ℝ H) [V.HasOrthogonalProjection] (c : ℝ) (x : H) :
    decouplingVec V (c • x) = |c| • decouplingVec V x := by
  ext i
  fin_cases i <;> simp [norm_smul]

/-- The Euclidean norm of `decouplingVec V x` equals `‖x‖` by Pythagoras. -/
@[simp]
theorem norm_decouplingVec (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    ‖decouplingVec V x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, decouplingVec_apply_zero, decouplingVec_apply_one,
    ← V.norm_sq_eq_add_norm_sq_starProjection x]

/-- `decouplingVec V x = 0` if and only if `x = 0`. -/
@[simp]
theorem decouplingVec_eq_zero_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection] {x : H} :
    decouplingVec V x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_decouplingVec, norm_eq_zero]

/-- Reflection across `V` preserves `decouplingVec V x`. -/
theorem decouplingVec_reflection (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingVec V (V.starProjection x - Vᗮ.starProjection x) = decouplingVec V x := by
  have h0 : V.starProjection (V.starProjection x - Vᗮ.starProjection x) = V.starProjection x := by
    rw [map_sub, V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x),
      V.starProjection_apply_eq_zero_iff.mpr (Vᗮ.starProjection_apply_mem x), sub_zero]
  have h1 :
      Vᗮ.starProjection (V.starProjection x - Vᗮ.starProjection x) = -Vᗮ.starProjection x := by
    rw [map_sub, V.starProjection_orthogonal_apply_eq_zero (V.starProjection_apply_mem x),
      Vᗮ.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem x), zero_sub]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, decouplingVec_apply_zero, decouplingVec_apply_zero, h0]
  · rw [Fin.mk_one, decouplingVec_apply_one, decouplingVec_apply_one, h1, norm_neg]

/-- The projection decoupling functional associated with `V`, defined as the inner product
`⟪decouplingVec V x, decouplingVec V y⟫_ℝ`. -/
@[expose] noncomputable def decouplingFun (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) : ℝ :=
  ⟪decouplingVec V x, decouplingVec V y⟫_ℝ

/-- Definitional formula for `PaperLib.InnerProductSpace.decouplingFun`. -/
theorem decouplingFun_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x y = ⟪decouplingVec V x, decouplingVec V y⟫_ℝ :=
  rfl

/-- Explicit sum-of-products formula for `decouplingFun V x y`. -/
theorem decouplingFun_eq_add (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x y =
      ‖V.starProjection x‖ * ‖V.starProjection y‖ +
        ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ := by
  rw [decouplingFun_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Left zero law for `decouplingFun`. -/
@[simp]
theorem decouplingFun_zero_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (y : H) :
    decouplingFun V 0 y = 0 := by
  simp [decouplingFun_def]

/-- Right zero law for `decouplingFun`. -/
@[simp]
theorem decouplingFun_zero_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingFun V x 0 = 0 := by
  simp [decouplingFun_def]

/-- Left negation invariance of `decouplingFun`. -/
@[simp]
theorem decouplingFun_neg_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V (-x) y = decouplingFun V x y := by
  simp [decouplingFun_def]

/-- Right negation invariance of `decouplingFun`. -/
@[simp]
theorem decouplingFun_neg_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x (-y) = decouplingFun V x y := by
  simp [decouplingFun_def]

/-- The $2 \times 2$ Lagrange--Dragomir matrix whose rows are `decouplingVec V x` and
`decouplingVec V y`. -/
@[expose] noncomputable def decouplingMatrix (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then decouplingVec V x j else decouplingVec V y j

/-- Definitional formula for `PaperLib.InnerProductSpace.decouplingMatrix`. -/
theorem decouplingMatrix_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingMatrix V x y =
      Matrix.of fun i j ↦ if i = 0 then decouplingVec V x j else decouplingVec V y j :=
  rfl

/-- Entrywise evaluation of `PaperLib.InnerProductSpace.decouplingMatrix`. -/
@[simp, grind =]
theorem decouplingMatrix_apply (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) (i j : Fin 2) :
    decouplingMatrix V x y i j =
      if i = 0 then decouplingVec V x j else decouplingVec V y j :=
  rfl

/-- Determinant of `decouplingMatrix V x y`. -/
theorem det_decouplingMatrix (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    (decouplingMatrix V x y).det =
      ‖V.starProjection x‖ * ‖Vᗮ.starProjection y‖ -
        ‖Vᗮ.starProjection x‖ * ‖V.starProjection y‖ := by
  rw [Matrix.det_fin_two]
  simp

end DecouplingDef

section DecouplingProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma starProjection_orthogonal_orthogonal (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x : H) :
    Vᗮᗮ.starProjection x = V.starProjection x := by
  rw [Vᗮ.starProjection_orthogonal_val, V.starProjection_orthogonal_val, sub_sub_cancel]

/-- On the diagonal `x = y`, `decouplingFun V x x` equals `‖x‖ ^ 2`. -/
theorem decouplingFun_self (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    decouplingFun V x x = ‖x‖ ^ 2 := by
  rw [decouplingFun_def, real_inner_self_eq_norm_sq, norm_decouplingVec]

/-- Replacing `V` by its orthogonal complement `Vᗮ` leaves `decouplingFun` unchanged. -/
theorem decouplingFun_orthogonal (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun Vᗮ x y = decouplingFun V x y := by
  rw [decouplingFun_eq_add, decouplingFun_eq_add,
    starProjection_orthogonal_orthogonal, starProjection_orthogonal_orthogonal, add_comm]

/-- `decouplingFun V x y` is always nonnegative. -/
theorem decouplingFun_nonneg (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    0 ≤ decouplingFun V x y := by
  rw [decouplingFun_eq_add]
  positivity

/-- Symmetry of `decouplingFun` in its vector arguments. -/
theorem decouplingFun_comm (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x y = decouplingFun V y x := by
  rw [decouplingFun_def, decouplingFun_def, real_inner_comm]

/-- Left positive homogeneity of `decouplingFun`. -/
theorem decouplingFun_smul_left (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (a : ℝ) (x y : H) :
    decouplingFun V (a • x) y = |a| * decouplingFun V x y := by
  rw [decouplingFun_def, decouplingVec_smul, real_inner_smul_left, ← decouplingFun_def]

/-- Right positive homogeneity of `decouplingFun`. -/
theorem decouplingFun_smul_right (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (a : ℝ) (x y : H) :
    decouplingFun V x (a • y) = |a| * decouplingFun V x y := by
  rw [decouplingFun_comm, decouplingFun_smul_left, decouplingFun_comm]

/-- Joint absolute homogeneity `decouplingFun V (a • x) (b • y) = |a * b| * decouplingFun V x y`. -/
theorem decouplingFun_smul_smul (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (a b : ℝ) (x y : H) :
    decouplingFun V (a • x) (b • y) = |a * b| * decouplingFun V x y := by
  rw [decouplingFun_smul_left, decouplingFun_smul_right, abs_mul, mul_assoc]

/-- Left subadditivity of `decouplingFun`. -/
theorem decouplingFun_add_le (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x x' y : H) :
    decouplingFun V (x + x') y ≤ decouplingFun V x y + decouplingFun V x' y := by
  rw [decouplingFun_eq_add, decouplingFun_eq_add, decouplingFun_eq_add, map_add, map_add]
  have h1 : ‖V.starProjection x + V.starProjection x'‖ * ‖V.starProjection y‖ ≤
      (‖V.starProjection x‖ + ‖V.starProjection x'‖) * ‖V.starProjection y‖ :=
    mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  have h2 : ‖Vᗮ.starProjection x + Vᗮ.starProjection x'‖ * ‖Vᗮ.starProjection y‖ ≤
      (‖Vᗮ.starProjection x‖ + ‖Vᗮ.starProjection x'‖) * ‖Vᗮ.starProjection y‖ :=
    mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  linarith

/-- Right subadditivity of `decouplingFun`. -/
theorem decouplingFun_add_right_le (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y y' : H) :
    decouplingFun V x (y + y') ≤ decouplingFun V x y + decouplingFun V x y' := by
  rw [decouplingFun_comm, decouplingFun_comm V x y, decouplingFun_comm V x y']
  exact decouplingFun_add_le V y y' x

/-- Evaluating `decouplingFun` on `V.starProjection x` isolates the `V`-component norm product. -/
theorem decouplingFun_starProjection_left (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) :
    decouplingFun V (V.starProjection x) y = ‖V.starProjection x‖ * ‖V.starProjection y‖ := by
  rw [decouplingFun_eq_add, V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x),
    V.starProjection_orthogonal_apply_eq_zero (V.starProjection_apply_mem x), norm_zero, zero_mul,
    add_zero]

/-- Evaluating `decouplingFun` on `V.starProjection y` in the second argument. -/
theorem decouplingFun_starProjection_right (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) :
    decouplingFun V x (V.starProjection y) = ‖V.starProjection x‖ * ‖V.starProjection y‖ := by
  rw [decouplingFun_comm, decouplingFun_starProjection_left, mul_comm]

/-- Evaluating `decouplingFun` on `Vᗮ.starProjection x` isolates the `Vᗮ`-component norm
product. -/
theorem decouplingFun_orthogonal_starProjection_left (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V (Vᗮ.starProjection x) y = ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ := by
  rw [decouplingFun_eq_add, V.starProjection_apply_eq_zero_iff.mpr (Vᗮ.starProjection_apply_mem x),
    Vᗮ.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem x), norm_zero, zero_mul,
    zero_add]

/-- Evaluating `decouplingFun` on `Vᗮ.starProjection y` in the second argument. -/
theorem decouplingFun_orthogonal_starProjection_right (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x (Vᗮ.starProjection y) = ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ := by
  rw [decouplingFun_comm, decouplingFun_orthogonal_starProjection_left, mul_comm]

/-- Left invariance of `decouplingFun` under reflection `V.starProjection x - Vᗮ.starProjection x`
across `V`. -/
theorem decouplingFun_reflection_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V (V.starProjection x - Vᗮ.starProjection x) y = decouplingFun V x y := by
  rw [decouplingFun_def, decouplingVec_reflection, ← decouplingFun_def]

/-- Right invariance of `decouplingFun` under reflection across `V`. -/
theorem decouplingFun_reflection_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x (V.starProjection y - Vᗮ.starProjection y) = decouplingFun V x y := by
  rw [decouplingFun_comm, decouplingFun_reflection_left, decouplingFun_comm]

/-- If `x ∈ V` and `y ∈ Vᗮ`, then `decouplingFun V x y = 0`. -/
theorem decouplingFun_eq_zero_of_mem_of_mem_orthogonal (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] {x y : H} (hx : x ∈ V) (hy : y ∈ Vᗮ) :
    decouplingFun V x y = 0 := by
  rw [decouplingFun_eq_add, V.starProjection_apply_eq_zero_iff.mpr hy,
    V.starProjection_orthogonal_apply_eq_zero hx, norm_zero, mul_zero, zero_mul, add_zero]

/-- Orthogonal splitting of the inner product along `V` and `Vᗮ`:
`⟪x, y⟫_ℝ = ⟪V.starProjection x, V.starProjection y⟫_ℝ +
⟪Vᗮ.starProjection x, Vᗮ.starProjection y⟫_ℝ`. -/
theorem inner_eq_inner_starProjection_add (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) :
    ⟪x, y⟫_ℝ =
      ⟪V.starProjection x, V.starProjection y⟫_ℝ +
        ⟪Vᗮ.starProjection x, Vᗮ.starProjection y⟫_ℝ := by
  have h01 : ⟪V.starProjection x, Vᗮ.starProjection y⟫_ℝ = 0 :=
    (V.mem_orthogonal _).1 (Vᗮ.starProjection_apply_mem y) _ (V.starProjection_apply_mem x)
  have h10 : ⟪Vᗮ.starProjection x, V.starProjection y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (V.mem_orthogonal _).1 (Vᗮ.starProjection_apply_mem x) _ (V.starProjection_apply_mem y)
  conv_lhs =>
    rw [← V.starProjection_add_starProjection_orthogonal x,
      ← V.starProjection_add_starProjection_orthogonal y]
  simp only [inner_add_left, inner_add_right, h01, h10, add_zero, zero_add]

/-- Lower Cauchy--Schwarz refinement: `|⟪x, y⟫_ℝ| ≤ decouplingFun V x y`. -/
theorem abs_inner_le_decouplingFun (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    |⟪x, y⟫_ℝ| ≤ decouplingFun V x y := by
  rw [inner_eq_inner_starProjection_add V x y, decouplingFun_eq_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- Lagrange--Dragomir determinant identity for `decouplingFun`:
`decouplingFun V x x * decouplingFun V y y - decouplingFun V x y ^ 2 =
(decouplingMatrix V x y).det ^ 2`. -/
theorem decouplingFun_self_mul_sub_sq (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x x * decouplingFun V y y - decouplingFun V x y ^ 2 =
      (decouplingMatrix V x y).det ^ 2 := by
  rw [decouplingFun_eq_add, decouplingFun_eq_add, decouplingFun_eq_add, det_decouplingMatrix]
  ring

/-- Upper Cauchy--Schwarz comparison: `decouplingFun V x y ≤ ‖x‖ * ‖y‖`. -/
theorem decouplingFun_le_norm_mul_norm (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    decouplingFun V x y ≤ ‖x‖ * ‖y‖ := by
  rw [decouplingFun_def]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_decouplingVec, norm_decouplingVec])

/-- Dragomir determinantal refinement of Cauchy--Schwarz:
`(decouplingMatrix V x y).det ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - |⟪x, y⟫_ℝ| ^ 2`. -/
theorem det_decouplingMatrix_sq_le (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    (decouplingMatrix V x y).det ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - |⟪x, y⟫_ℝ| ^ 2 := by
  rw [← decouplingFun_self_mul_sub_sq, decouplingFun_self V x, decouplingFun_self V y]
  have hsq : |⟪x, y⟫_ℝ| ^ 2 ≤ decouplingFun V x y ^ 2 :=
    sq_le_sq₀ (abs_nonneg _) (decouplingFun_nonneg V x y) |>.mpr
      (abs_inner_le_decouplingFun V x y)
  linarith

/-- Equivalent additive form of Dragomir's determinantal Cauchy--Schwarz refinement:
`|⟪x, y⟫_ℝ| ^ 2 + (decouplingMatrix V x y).det ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2`. -/
theorem abs_inner_sq_add_det_decouplingMatrix_sq_le (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    |⟪x, y⟫_ℝ| ^ 2 + (decouplingMatrix V x y).det ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  linarith [det_decouplingMatrix_sq_le V x y]

end DecouplingProps

section ProjectionCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection covariance of `x` and `y` relative to `V`, defined as the inner product
`⟪x - V.starProjection x, y - V.starProjection y⟫_ℝ` of their orthogonal residuals. -/
@[expose] noncomputable def projCov (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) : ℝ :=
  ⟪x - V.starProjection x, y - V.starProjection y⟫_ℝ

/-- Definitional formula for `PaperLib.InnerProductSpace.projCov`. -/
theorem projCov_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = ⟪x - V.starProjection x, y - V.starProjection y⟫_ℝ :=
  rfl

/-- Projection covariance as the inner product of the orthogonal-complement projections
`Vᗮ.starProjection x` and `Vᗮ.starProjection y`. -/
theorem projCov_eq_inner_orthogonal (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = ⟪Vᗮ.starProjection x, Vᗮ.starProjection y⟫_ℝ := by
  rw [projCov_def, V.starProjection_orthogonal_val, V.starProjection_orthogonal_val]

/-- Projection covariance identity `projCov V x y = ⟪x, y⟫_ℝ - ⟪V.starProjection x, y⟫_ℝ`. -/
theorem projCov_eq_sub (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = ⟪x, y⟫_ℝ - ⟪V.starProjection x, y⟫_ℝ := by
  rw [projCov_def, inner_sub_right,
    V.starProjection_inner_eq_zero x (V.starProjection y) (V.starProjection_apply_mem y),
    sub_zero, inner_sub_left]

/-- Right-projected form `projCov V x y = ⟪x, y⟫_ℝ - ⟪x, V.starProjection y⟫_ℝ`. -/
theorem projCov_eq_sub_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = ⟪x, y⟫_ℝ - ⟪x, V.starProjection y⟫_ℝ := by
  rw [projCov_eq_sub, V.inner_starProjection_left_eq_right]

/-- Symmetric projected form
`projCov V x y = ⟪x, y⟫_ℝ - ⟪V.starProjection x, V.starProjection y⟫_ℝ`. -/
theorem projCov_eq_sub_starProjection (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = ⟪x, y⟫_ℝ - ⟪V.starProjection x, V.starProjection y⟫_ℝ := by
  linarith [inner_eq_inner_starProjection_add V x y, projCov_eq_inner_orthogonal V x y]

/-- Symmetry of projection covariance. -/
theorem projCov_comm (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y = projCov V y x := by
  rw [projCov_def, projCov_def, real_inner_comm]

/-- Left additivity of projection covariance. -/
theorem projCov_add_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x x' y : H) :
    projCov V (x + x') y = projCov V x y + projCov V x' y := by
  simp only [projCov_eq_inner_orthogonal, map_add, inner_add_left]

/-- Right additivity of projection covariance. -/
theorem projCov_add_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y y' : H) :
    projCov V x (y + y') = projCov V x y + projCov V x y' := by
  simp only [projCov_eq_inner_orthogonal, map_add, inner_add_right]

/-- Left scalar homogeneity of projection covariance. -/
theorem projCov_smul_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (c : ℝ) (x y : H) :
    projCov V (c • x) y = c * projCov V x y := by
  simp only [projCov_eq_inner_orthogonal, map_smul, real_inner_smul_left]

/-- Right scalar homogeneity of projection covariance. -/
theorem projCov_smul_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (c : ℝ) (x y : H) :
    projCov V x (c • y) = c * projCov V x y := by
  simp only [projCov_eq_inner_orthogonal, map_smul, real_inner_smul_right]

/-- Left zero law for projection covariance. -/
@[simp]
theorem projCov_zero_left (V : Submodule ℝ H) [V.HasOrthogonalProjection] (y : H) :
    projCov V 0 y = 0 := by
  simp [projCov_eq_inner_orthogonal]

/-- Right zero law for projection covariance. -/
@[simp]
theorem projCov_zero_right (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projCov V x 0 = 0 := by
  simp [projCov_eq_inner_orthogonal]

/-- Projection covariance bundled as a symmetric bilinear form `LinearMap.BilinForm ℝ H`. -/
@[expose] noncomputable def projCovBilin (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    LinearMap.BilinForm ℝ H :=
  LinearMap.mk₂ ℝ (projCov V) (projCov_add_left V) (projCov_smul_left V)
    (projCov_add_right V) (projCov_smul_right V)

/-- Definitional formula for `PaperLib.InnerProductSpace.projCovBilin`. -/
theorem projCovBilin_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    projCovBilin V = LinearMap.mk₂ ℝ (projCov V) (projCov_add_left V) (projCov_smul_left V)
      (projCov_add_right V) (projCov_smul_right V) :=
  rfl

/-- Evaluation of `projCovBilin V` at `(x, y)` equals `projCov V x y`. -/
@[simp, grind =]
theorem projCovBilin_apply (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCovBilin V x y = projCov V x y :=
  rfl

/-- `projCovBilin V` is a symmetric bilinear form. -/
theorem isSymm_projCovBilin (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    (projCovBilin V).IsSymm :=
  ⟨fun x y ↦ projCov_comm V x y⟩

/-- Projection variance of `x` relative to `V`, defined as `projCov V x x`. -/
@[expose] noncomputable def projVar (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) : ℝ :=
  projCov V x x

/-- Definitional formula for `PaperLib.InnerProductSpace.projVar`. -/
theorem projVar_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projVar V x = projCov V x x :=
  rfl

/-- Projection variance equals the squared norm of the orthogonal complement projection:
`projVar V x = ‖Vᗮ.starProjection x‖ ^ 2`. -/
theorem projVar_eq_orthogonal_norm_sq (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projVar V x = ‖Vᗮ.starProjection x‖ ^ 2 := by
  rw [projVar_def, projCov_eq_inner_orthogonal, real_inner_self_eq_norm_sq]

/-- Pythagorean formula `projVar V x = ‖x‖ ^ 2 - ‖V.starProjection x‖ ^ 2`. -/
theorem projVar_eq_norm_sq_sub (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projVar V x = ‖x‖ ^ 2 - ‖V.starProjection x‖ ^ 2 := by
  linarith [projVar_eq_orthogonal_norm_sq V x, V.norm_sq_eq_add_norm_sq_starProjection x]

/-- Projection variance is always nonnegative. -/
theorem projVar_nonneg (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    0 ≤ projVar V x := by
  rw [projVar_eq_orthogonal_norm_sq]
  exact sq_nonneg _

/-- Projection variance of `0` is `0`. -/
@[simp]
theorem projVar_zero (V : Submodule ℝ H) [V.HasOrthogonalProjection] : projVar V 0 = 0 := by
  simp [projVar_def]

/-- Projection variance is invariant under negation. -/
@[simp]
theorem projVar_neg (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projVar V (-x) = projVar V x := by
  simp only [projVar_eq_orthogonal_norm_sq, map_neg, norm_neg]

/-- Scaling `x` by `c : ℝ` scales `projVar V x` by `c ^ 2`. -/
@[simp]
theorem projVar_smul (V : Submodule ℝ H) [V.HasOrthogonalProjection] (c : ℝ) (x : H) :
    projVar V (c • x) = c ^ 2 * projVar V x := by
  rw [projVar_eq_orthogonal_norm_sq, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    projVar_eq_orthogonal_norm_sq]

/-- Projection variance is bounded above by `‖x‖ ^ 2`. -/
theorem projVar_le_norm_sq (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : H) :
    projVar V x ≤ ‖x‖ ^ 2 := by
  linarith [projVar_eq_norm_sq_sub V x, sq_nonneg ‖V.starProjection x‖]

/-- `projVar V x = 0` if and only if `x ∈ V`. -/
theorem projVar_eq_zero_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection] {x : H} :
    projVar V x = 0 ↔ x ∈ V := by
  rw [projVar_eq_orthogonal_norm_sq, sq_eq_zero_iff, norm_eq_zero,
    Vᗮ.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

end ProjectionCovariance

section EnhancedInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy--Schwarz bound on projection covariance:
`|projCov V x y| ≤ ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖`. -/
theorem abs_projCov_le (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    |projCov V x y| ≤ ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ := by
  rw [projCov_eq_inner_orthogonal]
  exact abs_real_inner_le_norm _ _

/-- Variance-covariance Cauchy--Schwarz inequality:
`projCov V x y ^ 2 ≤ projVar V x * projVar V y`. -/
theorem projCov_sq_le (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x y : H) :
    projCov V x y ^ 2 ≤ projVar V x * projVar V y := by
  rw [projVar_eq_orthogonal_norm_sq, projVar_eq_orthogonal_norm_sq, ← mul_pow, ← sq_abs]
  exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (abs_projCov_le V x y)

/-- Reflection inner-product identity `2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ =
⟪V.starProjection x - Vᗮ.starProjection x, y⟫_ℝ`. -/
theorem two_mul_inner_starProjection_sub_eq (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (x y : H) :
    2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ =
      ⟪V.starProjection x - Vᗮ.starProjection x, y⟫_ℝ := by
  have hx : ⟪x, y⟫_ℝ = ⟪V.starProjection x, y⟫_ℝ + ⟪Vᗮ.starProjection x, y⟫_ℝ := by
    conv_lhs => rw [← V.starProjection_add_starProjection_orthogonal x, inner_add_left]
  rw [hx, inner_sub_left]
  ring

/-- Enhanced subspace Richard inequality:
`|2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ decouplingFun V x y`. -/
theorem abs_two_mul_inner_starProjection_sub_le (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    |2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ decouplingFun V x y := by
  rw [two_mul_inner_starProjection_sub_eq]
  exact (abs_inner_le_decouplingFun V _ y).trans_eq (decouplingFun_reflection_left V x y)

/-- Enhanced subspace Buzano inequality:
`2 * |⟪V.starProjection x, y⟫_ℝ| ≤ decouplingFun V x y + |⟪x, y⟫_ℝ|`. -/
theorem two_mul_abs_inner_starProjection_le (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    2 * |⟪V.starProjection x, y⟫_ℝ| ≤ decouplingFun V x y + |⟪x, y⟫_ℝ| := by
  have h1 : 2 * |⟪V.starProjection x, y⟫_ℝ| = |2 * ⟪V.starProjection x, y⟫_ℝ| := by
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have h2 : |2 * ⟪V.starProjection x, y⟫_ℝ| ≤
      |2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ| + |⟪x, y⟫_ℝ| := by
    simpa using abs_add_le (2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ) ⟪x, y⟫_ℝ
  linarith [abs_two_mul_inner_starProjection_sub_le V x y]

/-- Covariance refinement of the triangle inequality for inner products:
`|⟪x, y⟫_ℝ| ≤ ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ + |⟪V.starProjection x, y⟫_ℝ|`. -/
theorem abs_inner_le_add_abs_inner_starProjection (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    |⟪x, y⟫_ℝ| ≤
      ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ + |⟪V.starProjection x, y⟫_ℝ| := by
  have hadd : |⟪x, y⟫_ℝ| ≤ |projCov V x y| + |⟪V.starProjection x, y⟫_ℝ| := by
    simpa [projCov_eq_sub] using abs_add_le (projCov V x y) ⟪V.starProjection x, y⟫_ℝ
  linarith [abs_projCov_le V x y]

/-- Reverse covariance bound on projected inner products:
`|⟪V.starProjection x, y⟫_ℝ| ≤ ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ + |⟪x, y⟫_ℝ|`. -/
theorem abs_inner_starProjection_le (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    |⟪V.starProjection x, y⟫_ℝ| ≤
      ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection y‖ + |⟪x, y⟫_ℝ| := by
  have hsub : ⟪V.starProjection x, y⟫_ℝ = ⟪x, y⟫_ℝ - projCov V x y := by
    linarith [projCov_eq_sub V x y]
  rw [hsub]
  exact (abs_sub _ _).trans (by linarith [abs_projCov_le V x y])

/-- Subspace Richard norm inequality:
`|2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_two_mul_inner_starProjection_sub_le_norm (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    |2 * ⟪V.starProjection x, y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  (abs_two_mul_inner_starProjection_sub_le V x y).trans (decouplingFun_le_norm_mul_norm V x y)

/-- Subspace Buzano norm inequality:
`2 * |⟪V.starProjection x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ + |⟪x, y⟫_ℝ|`. -/
theorem two_mul_abs_inner_starProjection_le_norm (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (x y : H) :
    2 * |⟪V.starProjection x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ + |⟪x, y⟫_ℝ| := by
  linarith [two_mul_abs_inner_starProjection_le V x y, decouplingFun_le_norm_mul_norm V x y]

end EnhancedInequalities

section UnitVectorSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal projection onto the line spanned by a unit vector `z` (`‖z‖ = 1`). -/
theorem starProjection_span_singleton_unit {z : H} (hz : ‖z‖ = 1) (x : H) :
    (Submodule.span ℝ {z}).starProjection x = ⟪x, z⟫_ℝ • z := by
  rw [Submodule.starProjection_unit_singleton ℝ hz x, real_inner_comm]

/-- Projection covariance relative to the line spanned by a unit vector `z` (`‖z‖ = 1`). -/
theorem projCov_span_singleton_unit {z : H} (hz : ‖z‖ = 1) (x y : H) :
    projCov (Submodule.span ℝ {z}) x y = ⟪x, y⟫_ℝ - ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ := by
  rw [projCov_eq_sub, starProjection_span_singleton_unit hz x, real_inner_smul_left,
    real_inner_comm (x := z) (y := y)]

/-- **Buzano's inequality** for a unit vector `z` (`‖z‖ = 1`):
`2 * |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| ≤ ‖x‖ * ‖y‖ + |⟪x, y⟫_ℝ|`. -/
theorem two_mul_abs_inner_mul_inner_le {z : H} (hz : ‖z‖ = 1) (x y : H) :
    2 * |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| ≤ ‖x‖ * ‖y‖ + |⟪x, y⟫_ℝ| := by
  have hb := two_mul_abs_inner_starProjection_le_norm (Submodule.span ℝ {z}) x y
  rw [starProjection_span_singleton_unit hz x, real_inner_smul_left,
    real_inner_comm (x := y) (y := z)] at hb
  exact hb

/-- **Richard's inequality** for a unit vector `z` (`‖z‖ = 1`):
`|2 * (⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) - ⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_two_mul_inner_mul_inner_sub_le {z : H} (hz : ‖z‖ = 1) (x y : H) :
    |2 * (⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) - ⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := by
  have hr := abs_two_mul_inner_starProjection_sub_le_norm (Submodule.span ℝ {z}) x y
  rw [starProjection_span_singleton_unit hz x, real_inner_smul_left,
    real_inner_comm (x := y) (y := z)] at hr
  exact hr

/-- **Walker's refinement** of Cauchy--Schwarz for a unit vector `z` (`‖z‖ = 1`), together with
its exact identification with `decouplingFun (Submodule.span ℝ {z}) x y`. -/
theorem abs_inner_le_decouplingFun_span_singleton {z : H} (hz : ‖z‖ = 1) (x y : H) :
    |⟪x, y⟫_ℝ| ≤
        ‖(Submodule.span ℝ {z})ᗮ.starProjection x‖ *
          ‖(Submodule.span ℝ {z})ᗮ.starProjection y‖ +
          |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| ∧
      ‖(Submodule.span ℝ {z})ᗮ.starProjection x‖ *
          ‖(Submodule.span ℝ {z})ᗮ.starProjection y‖ +
          |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| =
        decouplingFun (Submodule.span ℝ {z}) x y := by
  have hdec : decouplingFun (Submodule.span ℝ {z}) x y =
      ‖(Submodule.span ℝ {z})ᗮ.starProjection x‖ *
        ‖(Submodule.span ℝ {z})ᗮ.starProjection y‖ +
        |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| := by
    rw [decouplingFun_eq_add, starProjection_span_singleton_unit hz x,
      starProjection_span_singleton_unit hz y, norm_smul, norm_smul, hz, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, add_comm]
  exact ⟨(abs_inner_le_decouplingFun (Submodule.span ℝ {z}) x y).trans_eq hdec, hdec.symm⟩

/-- Norm of the orthogonal complement projection onto `(Submodule.span ℝ {z})ᗮ` for a unit
vector `z` (`‖z‖ = 1`). -/
theorem norm_orthogonal_starProjection_span_singleton_unit {z : H} (hz : ‖z‖ = 1) (x : H) :
    ‖(Submodule.span ℝ {z})ᗮ.starProjection x‖ = √(‖x‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) := by
  have hsq : ‖(Submodule.span ℝ {z})ᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2 := by
    have hp := (Submodule.span ℝ {z}).norm_sq_eq_add_norm_sq_starProjection x
    rw [starProjection_span_singleton_unit hz x, norm_smul, hz, mul_one, Real.norm_eq_abs,
      sq_abs] at hp
    linarith
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Radical form of **Walker's inequality** for a unit vector `z` (`‖z‖ = 1`):
`|⟪x, y⟫_ℝ| ≤ √(‖x‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) * √(‖y‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) + |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ|`. -/
theorem abs_inner_le_sqrt_sub_sq_mul_sqrt_sub_sq {z : H} (hz : ‖z‖ = 1) (x y : H) :
    |⟪x, y⟫_ℝ| ≤
      √(‖x‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) * √(‖y‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) + |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| := by
  have hw := (abs_inner_le_decouplingFun_span_singleton hz x y).1
  rwa [norm_orthogonal_starProjection_span_singleton_unit hz x,
    norm_orthogonal_starProjection_span_singleton_unit hz y] at hw

end UnitVectorSpecializations

section Witnesses

private noncomputable def finTwoAxisSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}

private lemma norm_finTwoAxis_basis :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private lemma norm_starProjection_finTwoAxis (x : EuclideanSpace ℝ (Fin 2)) :
    ‖finTwoAxisSubmodule.starProjection x‖ = |x 0| := by
  rw [finTwoAxisSubmodule, starProjection_span_singleton_unit norm_finTwoAxis_basis x,
    norm_smul, norm_finTwoAxis_basis, mul_one, Real.norm_eq_abs]
  simp [EuclideanSpace.inner_single_right]

private lemma norm_orthogonal_starProjection_finTwoAxis (x : EuclideanSpace ℝ (Fin 2)) :
    ‖finTwoAxisSubmoduleᗮ.starProjection x‖ = |x 1| := by
  have hdecomp : finTwoAxisSubmoduleᗮ.starProjection x =
      x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [finTwoAxisSubmodule.starProjection_orthogonal_val, finTwoAxisSubmodule,
      starProjection_span_singleton_unit norm_finTwoAxis_basis x]
    ext i
    fin_cases i <;> simp [EuclideanSpace.inner_single_right]
  rw [hdecomp, norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1,
    mul_one, Real.norm_eq_abs]

private lemma decouplingFun_finTwoAxis (x y : EuclideanSpace ℝ (Fin 2)) :
    decouplingFun finTwoAxisSubmodule x y = |x 0| * |y 0| + |x 1| * |y 1| := by
  rw [decouplingFun_eq_add, norm_starProjection_finTwoAxis, norm_starProjection_finTwoAxis,
    norm_orthogonal_starProjection_finTwoAxis, norm_orthogonal_starProjection_finTwoAxis]

private lemma det_decouplingMatrix_finTwoAxis (x y : EuclideanSpace ℝ (Fin 2)) :
    (decouplingMatrix finTwoAxisSubmodule x y).det = |x 0| * |y 1| - |x 1| * |y 0| := by
  rw [det_decouplingMatrix, norm_starProjection_finTwoAxis, norm_starProjection_finTwoAxis,
    norm_orthogonal_starProjection_finTwoAxis, norm_orthogonal_starProjection_finTwoAxis]

-- Planar witness on `EuclideanSpace ℝ (Fin 2)` showing strict separation in both
-- `|⟪x, y⟫_ℝ| < decouplingFun V x y` and `decouplingFun V x y < ‖x‖ * ‖y‖`.
example :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)),
      |⟪x, y⟫_ℝ| < decouplingFun V x y ∧ decouplingFun V x y < ‖x‖ * ‖y‖ := by
  refine ⟨finTwoAxisSubmodule, !₂[1, 1], !₂[1, -2], ?_, ?_⟩
  · rw [decouplingFun_finTwoAxis, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  · have hdec : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, -2] = 3 := by
      rw [decouplingFun_finTwoAxis]
      norm_num
    have hsq : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, -2] ^ 2 <
        (‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ *
          ‖(!₂[1, -2] : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by
      rw [hdec, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    exact (sq_lt_sq₀ (decouplingFun_nonneg _ _ _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

-- Planar witness on `EuclideanSpace ℝ (Fin 2)` attaining equality
-- `|⟪x, y⟫_ℝ| = decouplingFun V x y` while maintaining strict improvement
-- `decouplingFun V x y < ‖x‖ * ‖y‖` over the Cauchy--Schwarz bound.
example :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)),
      |⟪x, y⟫_ℝ| = decouplingFun V x y ∧ decouplingFun V x y < ‖x‖ * ‖y‖ := by
  refine ⟨finTwoAxisSubmodule, !₂[1, 1], !₂[1, 2], ?_, ?_⟩
  · rw [decouplingFun_finTwoAxis, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  · have hdec : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, 2] = 3 := by
      rw [decouplingFun_finTwoAxis]
      norm_num
    have hsq : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, 2] ^ 2 <
        (‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ *
          ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by
      rw [hdec, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    exact (sq_lt_sq₀ (decouplingFun_nonneg _ _ _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

-- Planar witness on `EuclideanSpace ℝ (Fin 2)` showing that `(decouplingMatrix V x y).det = 0`
-- (and hence `decouplingFun V x y = ‖x‖ * ‖y‖`) can hold for linearly independent
-- (non-proportional) vectors `x` and `y`.
example :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)),
      (decouplingMatrix V x y).det = 0 ∧ decouplingFun V x y = ‖x‖ * ‖y‖ ∧
        LinearIndependent ℝ ![x, y] := by
  refine ⟨finTwoAxisSubmodule, !₂[1, 1], !₂[1, -1], ?_, ?_, ?_⟩
  · rw [det_decouplingMatrix_finTwoAxis]
    norm_num
  · have hdec : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, -1] = 2 := by
      rw [decouplingFun_finTwoAxis]
      norm_num
    have hsq : decouplingFun finTwoAxisSubmodule !₂[1, 1] !₂[1, -1] ^ 2 =
        (‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ *
          ‖(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by
      rw [hdec, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    exact (sq_eq_sq₀ (decouplingFun_nonneg _ _ _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    intro i
    fin_cases i <;> simp <;> linarith

end Witnesses

end PaperLib.InnerProductSpace

end
