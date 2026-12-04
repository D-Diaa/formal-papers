module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# Linear Least Squares, Tikhonov Regularization, and Frobenius Low-Rank Approximation

This module develops the variational, spectral, and perturbation theory of overdetermined and
rank-deficient Euclidean linear systems `A x ≈ b` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Euclidean least-squares minimizers and Tikhonov regularization (`Matrix.IsLeastSquaresSol`,
   `Matrix.tikhonovObjective`, `Matrix.tikhonovMatrix`)**: variational characterization of
   least-squares solutions on `EuclideanSpace 𝕜 n`, concrete positive and negative separation
   witnesses on `EuclideanSpace ℝ (Fin 2)`, and the quadratic Tikhonov objective and damped
   operator `(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ`.
2. **Normal equations and unique minimum-norm characterization of `A.pinv.toEuclideanLin b`**:
   Pythagorean residual splitting via the orthogonal range projector `A * A.pinv`, three-way
   equivalence (`List.TFAE`) between least-squares minimization, the normal equations
   `Aᴴ * A *ᵥ x = Aᴴ *ᵥ b`, and range projection `A x = A A⁺ b`, together with Pythagorean
   minimum-norm decomposition and uniqueness of `A.pinv.toEuclideanLin b`.
3. **Tikhonov well-posedness, push-through duality, spectral-norm bounds, and zero-damping limit**:
   positive definiteness and invertibility of `Aᴴ * A + (lam : 𝕜) • 1` and
   `A * Aᴴ + (lam : 𝕜) • 1` for `0 < lam`, the push-through identity
   `A.tikhonovMatrix lam = Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹`, spectral bounds
   `‖(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)‖ ≤ 1` and `‖A.tikhonovMatrix lam‖ ≤ 1 / (2 * √lam)`,
   the exact quadratic excess identity and global uniqueness of `x_lam`, norm monotonicity in the
   damping parameter, and `O(lam)` convergence to `A.pinv` as `lam → 0⁺`.
4. **Mirsky–Eckart–Young Frobenius and spectral low-rank approximation (`Matrix.truncatedSVD`)**:
   universal Frobenius tail lower bound over all matrices of rank at most `k` via the rectangular
   singular-value Hoffman–Wielandt inequality, and constructive truncated singular-value
   approximation simultaneously attaining both the Frobenius tail error and the `k`-th singular
   value in the Euclidean spectral operator norm.

## Main declarations

- `Matrix.IsLeastSquaresSol`, `Matrix.tikhonovObjective`, `Matrix.tikhonovMatrix`: least-squares
  minimizers, Tikhonov quadratic objective, and Tikhonov regularized operator.
- `Matrix.norm_toEuclideanLin_sub_sq_eq_pinv`, `Matrix.isLeastSquaresSol_tfae`,
  `Matrix.isLeastSquaresSol_pinv`, `Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq`,
  `Matrix.existsUnique_isLeastSquaresSol_norm_eq`: normal equations and minimum-norm `A⁺ b`.
- `Matrix.posDef_conjTranspose_mul_self_add_smul_one`,
  `Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv`, `Matrix.l2_opNorm_tikhonovMatrix_le`,
  `Matrix.tikhonovObjective_sub_tikhonovMatrix`, `Matrix.isLeast_tikhonovObjective`,
  `Matrix.norm_tikhonovMatrix_toEuclideanLin_anti`,
  `Matrix.norm_tikhonovMatrix_toEuclideanLin_le_pinv`,
  `Matrix.l2_opNorm_tikhonovMatrix_sub_pinv_le`,
  `Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero`: Tikhonov regularization and zero-damping limit.
- `Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le`, `Matrix.truncatedSVD`,
  `Matrix.rank_truncatedSVD_le`, `Matrix.frobenius_norm_sub_truncatedSVD_sq`,
  `Matrix.l2_opNorm_sub_truncatedSVD`, `Matrix.norm_toEuclideanCLM_sub_truncatedSVD`:
  Mirsky–Eckart–Young low-rank approximation and simultaneous Frobenius/spectral attainment.
-/

@[expose] public section

open Unitary Filter
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Matrix

/-! ### Euclidean least-squares minimizers and Tikhonov operators -/

section Defs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace 𝕜 n` is a *Euclidean least-squares minimizer* for `A` and `b` if
`‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖` for every `y : EuclideanSpace 𝕜 n`. -/
def IsLeastSquaresSol (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    Prop :=
  ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖

/-- Definitional unfolding of `Matrix.IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    A.IsLeastSquaresSol b x ↔ ∀ y, ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ := Iff.rfl

/-- Simplification characterization of `Matrix.IsLeastSquaresSol`. -/
@[simp, grind =]
theorem isLeastSquaresSol_iff {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    A.IsLeastSquaresSol b x ↔ ∀ y, ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ := Iff.rfl

/-- If `A.toEuclideanLin x = b`, then `x` is a Euclidean least-squares minimizer for `(A, b)`. -/
theorem isLeastSquaresSol_of_toEuclideanLin_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) :
    A.IsLeastSquaresSol b x := fun y ↦ by
  rw [hx, sub_self, norm_zero]
  exact norm_nonneg _

/-- Every vector is a Euclidean least-squares minimizer for the zero matrix. -/
theorem isLeastSquaresSol_zero_left (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    (0 : Matrix m n 𝕜).IsLeastSquaresSol b x := by simp

/-- The zero vector is a Euclidean least-squares minimizer for a zero right-hand side. -/
theorem isLeastSquaresSol_zero_zero (A : Matrix m n 𝕜) :
    A.IsLeastSquaresSol 0 0 :=
  isLeastSquaresSol_of_toEuclideanLin_eq (map_zero _)

/-- The quadratic *Tikhonov objective* `‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖x‖ ^ 2` for `(A, b)`,
regularization parameter `lam : ℝ`, and candidate vector `x : EuclideanSpace 𝕜 n`. -/
noncomputable def tikhonovObjective (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (lam : ℝ)
    (x : EuclideanSpace 𝕜 n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖x‖ ^ 2

/-- Definitional formula for `Matrix.tikhonovObjective`. -/
theorem tikhonovObjective_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (lam : ℝ)
    (x : EuclideanSpace 𝕜 n) :
    A.tikhonovObjective b lam x = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖x‖ ^ 2 := rfl

/-- At zero damping `lam = 0`, the Tikhonov objective reduces to the squared Euclidean residual. -/
@[simp, grind =] theorem tikhonovObjective_zero_param (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    A.tikhonovObjective b 0 x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [tikhonovObjective]

/-- Evaluating the Tikhonov objective at `x = 0` yields `‖b‖ ^ 2`. -/
@[simp, grind =] theorem tikhonovObjective_at_zero (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (lam : ℝ) : A.tikhonovObjective b lam 0 = ‖b‖ ^ 2 := by simp [tikhonovObjective]

/-- The *Tikhonov regularized operator* `(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ : Matrix n m 𝕜` of
`A : Matrix m n 𝕜` at parameter `lam : ℝ` (with Mathlib's nonsingular inverse convention). -/
noncomputable def tikhonovMatrix (A : Matrix m n 𝕜) (lam : ℝ) : Matrix n m 𝕜 :=
  (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ

/-- Definitional formula for `Matrix.tikhonovMatrix`. -/
theorem tikhonovMatrix_def (A : Matrix m n 𝕜) (lam : ℝ) :
    A.tikhonovMatrix lam = (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ := rfl

/-- The Tikhonov regularized operator of the zero matrix is zero for every `lam : ℝ`. -/
@[simp, grind =] theorem tikhonovMatrix_zero_matrix (lam : ℝ) :
    (0 : Matrix m n 𝕜).tikhonovMatrix lam = 0 := by simp [tikhonovMatrix]

end Defs

section SeparationWitnesses

/-- Positive witness for `Matrix.IsLeastSquaresSol` on `EuclideanSpace ℝ (Fin 2)`: `diag(1, 0)`
with unachievable right-hand side `(1, 1)` admits `(1, 0)` as a least-squares minimizer. -/
theorem exists_isLeastSquaresSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ x ≠ 0 ∧ A.IsLeastSquaresSol b x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨A, b, x, fun hA ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) hA,
    fun hx ↦ by simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx, fun y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have hx0 : (A.toEuclideanLin x - b) 0 = 0 := by simp [A, b, x, toLpLin_apply]
  have hx1 : (A.toEuclideanLin x - b) 1 = -1 := by simp [A, b, x, toLpLin_apply]
  have hy1 : (A.toEuclideanLin y - b) 1 = -1 := by
    simp [A, b, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  rw [hx0, hx1, hy1, norm_zero, zero_pow two_ne_zero, zero_add]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Negative witness for `Matrix.IsLeastSquaresSol` on `EuclideanSpace ℝ (Fin 2)`: `0` is not a
least-squares minimizer for the identity matrix and nonzero target `(1, 0)`. -/
theorem exists_not_isLeastSquaresSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)),
      ¬ A.IsLeastSquaresSol b x := by
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨1, b, 0, fun h ↦ ?_⟩
  have hle := h b
  have hb0 : ‖b‖ ≠ 0 := by simp [b, PiLp.norm_single]
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, zero_sub, norm_neg, sub_self,
    norm_zero] at hle
  exact hb0 (le_antisymm hle (norm_nonneg b))

end SeparationWitnesses

/-! ### Normal equations and unique minimum-norm characterization of `A.pinv` -/

section LeastSquaresPinv

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_one_sub_mul_pinv (A : Matrix m n 𝕜) (z : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ⟪A.toEuclideanLin z, (1 - A * A.pinv).toEuclideanLin b⟫_𝕜 = 0 := by
  have hA : Aᴴ * (1 - A * A.pinv) = 0 := by
    calc Aᴴ * (1 - A * A.pinv)
        = Aᴴ - Aᴴ * (A * A.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Aᴴ - Aᴴ * (A * A.pinv)ᴴ := by rw [(isHermitian_mul_pinv A).eq]
      _ = Aᴴ - (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self]
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hA, map_zero, LinearMap.zero_apply,
    inner_zero_right]

/-- **Pythagorean residual splitting.** For every `A : Matrix m n 𝕜`, `b : EuclideanSpace 𝕜 m`,
and `x : EuclideanSpace 𝕜 n`, the residual `A x - b` splits orthogonally into `A (x - A⁺ b)` and
`-(1 - A A⁺) b`: `‖A x - b‖ ^ 2 = ‖A (x - A⁺ b)‖ ^ 2 + ‖(1 - A A⁺) b‖ ^ 2`. -/
theorem norm_toEuclideanLin_sub_sq_eq_pinv (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x - b‖ ^ 2 =
      ‖A.toEuclideanLin (x - A.pinv.toEuclideanLin b)‖ ^ 2 +
        ‖(1 - A * A.pinv).toEuclideanLin b‖ ^ 2 := by
  have hdecomp : A.toEuclideanLin x - b =
      A.toEuclideanLin (x - A.pinv.toEuclideanLin b) - (1 - A * A.pinv).toEuclideanLin b := by
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← toLpLin_mul_same]
    abel
  have horth := inner_toEuclideanLin_one_sub_mul_pinv A (x - A.pinv.toEuclideanLin b) b
  rw [hdecomp, sub_eq_add_neg, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
      (by rw [inner_neg_right, horth, neg_zero]),
    norm_neg, ← sq, ← sq]

/-- `x` is a Euclidean least-squares minimizer for `(A, b)` if and only if
`A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b`. -/
theorem isLeastSquaresSol_iff_toEuclideanLin_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    A.IsLeastSquaresSol b x ↔ A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b := by
  have hcomp : A.toEuclideanLin (A.pinv.toEuclideanLin b) = (A * A.pinv).toEuclideanLin b := by
    simp [toEuclideanLin, toLpLin_mul_same]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr
      (hx (A.pinv.toEuclideanLin b))
    rw [norm_toEuclideanLin_sub_sq_eq_pinv A b x,
      norm_toEuclideanLin_sub_sq_eq_pinv A b (A.pinv.toEuclideanLin b),
      sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hle
    have hzero : ‖A.toEuclideanLin (x - A.pinv.toEuclideanLin b)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (A.toEuclideanLin (x - A.pinv.toEuclideanLin b))])
        (norm_nonneg _)
    exact (sub_eq_zero.mp (by simpa [map_sub] using norm_eq_zero.mp hzero)).trans hcomp
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_sub_sq_eq_pinv A b x, norm_toEuclideanLin_sub_sq_eq_pinv A b y,
      map_sub, hx, hcomp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- `x` satisfies the Euclidean normal equations `(Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b`
if and only if `A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b`. -/
theorem normal_eq_iff_toEuclideanLin_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b ↔
      A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b := by
  have hcomp : A.toEuclideanLin (A.pinv.toEuclideanLin b) = (A * A.pinv).toEuclideanLin b := by
    simp [toEuclideanLin, toLpLin_mul_same]
  have hpinv : (Aᴴ * A).toEuclideanLin (A.pinv.toEuclideanLin b) = Aᴴ.toEuclideanLin b := by
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, conjTranspose_mul_self_mul_pinv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : (Aᴴ * A).toEuclideanLin (x - A.pinv.toEuclideanLin b) = 0 := by
      rw [map_sub, h, hpinv, sub_self]
    have hquad := A.inner_toEuclideanLin_toEuclideanLin 1 (x - A.pinv.toEuclideanLin b)
    have hinner : ⟪A.toEuclideanLin (x - A.pinv.toEuclideanLin b),
        A.toEuclideanLin (x - A.pinv.toEuclideanLin b)⟫_𝕜 = 0 := by
      simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hdiff,
        inner_zero_right] using hquad
    exact (sub_eq_zero.mp (by simpa [map_sub] using inner_self_eq_zero.mp hinner)).trans hcomp
  · calc (Aᴴ * A).toEuclideanLin x
        = Aᴴ.toEuclideanLin (A.toEuclideanLin x) := by simp [toEuclideanLin, toLpLin_mul_same]
      _ = Aᴴ.toEuclideanLin ((A * A.pinv).toEuclideanLin b) := by rw [h]
      _ = (Aᴴ * A * A.pinv).toEuclideanLin b := by
            simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
      _ = Aᴴ.toEuclideanLin b := by rw [conjTranspose_mul_self_mul_pinv]

/-- **Normal equations characterization of least-squares solutions.** `x` is a Euclidean
least-squares minimizer for `(A, b)` if and only if
`(Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b`. -/
theorem isLeastSquaresSol_iff_normal_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    A.IsLeastSquaresSol b x ↔ (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b :=
  isLeastSquaresSol_iff_toEuclideanLin_eq.trans normal_eq_iff_toEuclideanLin_eq.symm

omit [DecidableEq m] in
/-- Coordinate `mulVec` form of the normal equations characterization: `x` is a Euclidean
least-squares minimizer for `(A, b)` if and only if `(Aᴴ * A) *ᵥ x.ofLp = Aᴴ *ᵥ b.ofLp`. -/
theorem isLeastSquaresSol_iff_normal_mulVec {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} :
    A.IsLeastSquaresSol b x ↔ (Aᴴ * A) *ᵥ x.ofLp = Aᴴ *ᵥ b.ofLp := by
  classical
  rw [isLeastSquaresSol_iff_normal_eq, ← (WithLp.ofLp_injective 2).eq_iff]
  rfl

/-- **Three-way equivalence (`List.TFAE`) for Euclidean least-squares solutions**:
`IsLeastSquaresSol`, normal equations `(Aᴴ * A) x = Aᴴ b`, and `A x = (A * A.pinv) b`. -/
theorem isLeastSquaresSol_tfae (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    List.TFAE [A.IsLeastSquaresSol b x,
      (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b,
      A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b] := by
  tfae_have 1 ↔ 2 := isLeastSquaresSol_iff_normal_eq
  tfae_have 2 ↔ 3 := normal_eq_iff_toEuclideanLin_eq
  tfae_finish

/-- `A.pinv.toEuclideanLin b` is a Euclidean least-squares minimizer for `(A, b)`. -/
theorem isLeastSquaresSol_pinv (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    A.IsLeastSquaresSol b (A.pinv.toEuclideanLin b) := by
  rw [isLeastSquaresSol_iff_toEuclideanLin_eq]
  simp [toEuclideanLin, toLpLin_mul_same]

/-- **Pythagorean minimum-norm decomposition.** For every Euclidean least-squares minimizer `x` of
`(A, b)`, `x - A⁺ b` is orthogonal to `A⁺ b` and
`‖x‖ ^ 2 = ‖A.pinv.toEuclideanLin b‖ ^ 2 + ‖x - A.pinv.toEuclideanLin b‖ ^ 2`. -/
theorem norm_sq_eq_norm_pinv_sq_add_norm_sub_sq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.IsLeastSquaresSol b x) :
    ‖x‖ ^ 2 = ‖A.pinv.toEuclideanLin b‖ ^ 2 + ‖x - A.pinv.toEuclideanLin b‖ ^ 2 := by
  let x₀ := A.pinv.toEuclideanLin b
  let d := x - x₀
  have hAx : A.toEuclideanLin d = 0 := by
    dsimp [d, x₀]
    rw [map_sub, isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx]
    simp [toEuclideanLin, toLpLin_mul_same]
  have hpinv : A.pinv = Aᴴ * A.pinvᴴ * A.pinv := by
    calc A.pinv = (A.pinv * A) * A.pinv := (pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [conjTranspose_mul]
  have hx₀ : x₀ = Aᴴ.toEuclideanLin ((A.pinvᴴ * A.pinv).toEuclideanLin b) := by
    dsimp [x₀]
    conv_lhs => rw [hpinv]
    simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
  have horth : ⟪x₀, d⟫_𝕜 = 0 := by
    rw [hx₀, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hAx,
      inner_zero_right]
  conv_lhs => rw [(add_sub_cancel x₀ x).symm]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

/-- `A.pinv.toEuclideanLin b` has minimum Euclidean norm among all least-squares minimizers of
`(A, b)`. -/
theorem norm_pinv_toEuclideanLin_le {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.IsLeastSquaresSol b x) :
    ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Among Euclidean least-squares minimizers of `(A, b)`, equality `‖x‖ = ‖A.pinv.toEuclideanLin b‖`
holds if and only if `x = A.pinv.toEuclideanLin b`. -/
theorem norm_eq_norm_pinv_iff_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.IsLeastSquaresSol b x) :
    ‖x‖ = ‖A.pinv.toEuclideanLin b‖ ↔ x = A.pinv.toEuclideanLin b := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hx
  rw [hnorm] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

omit [DecidableEq m] in
/-- `A.pinv.toEuclideanLin b` is the unique least-squares minimizer of `(A, b)` of minimal
Euclidean norm. -/
theorem existsUnique_isLeastSquaresSol_norm_eq (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    ∃! x : EuclideanSpace 𝕜 n,
      A.IsLeastSquaresSol b x ∧
        ∀ y : EuclideanSpace 𝕜 n, A.IsLeastSquaresSol b y → ‖x‖ ≤ ‖y‖ := by
  classical
  refine ⟨A.pinv.toEuclideanLin b,
    ⟨isLeastSquaresSol_pinv A b, fun y hy ↦ norm_pinv_toEuclideanLin_le hy⟩, ?_⟩
  rintro x ⟨hx, hmin⟩
  exact (norm_eq_norm_pinv_iff_eq hx).mp
    (le_antisymm (hmin _ (isLeastSquaresSol_pinv A b)) (norm_pinv_toEuclideanLin_le hx))

end LeastSquaresPinv

/-! ### Tikhonov regularization well-posedness, dual identity, and zero-damping limit -/

section TikhonovPosDef

/-- For `0 < lam`, the damped Gram matrix `Aᴴ * A + (lam : 𝕜) • 1` is Hermitian positive
definite. -/
theorem posDef_conjTranspose_mul_self_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Finite n] [DecidableEq n] (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + (lam : 𝕜) • 1).PosDef :=
  PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self A)
    (PosDef.one.smul (by exact_mod_cast hlam : (0 : 𝕜) < (lam : 𝕜)))

/-- For `0 < lam`, the dual damped Gram matrix `A * Aᴴ + (lam : 𝕜) • 1` is Hermitian positive
definite. -/
theorem posDef_self_mul_conjTranspose_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [Finite m]
    [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    (A * Aᴴ + (lam : 𝕜) • 1).PosDef := by
  simpa only [conjTranspose_conjTranspose] using
    posDef_conjTranspose_mul_self_add_smul_one Aᴴ hlam

/-- For `0 < lam`, `Aᴴ * A + (lam : 𝕜) • 1` is nonsingular (`IsUnit`). -/
theorem isUnit_conjTranspose_mul_self_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Aᴴ * A + (lam : 𝕜) • 1) :=
  (posDef_conjTranspose_mul_self_add_smul_one A hlam).isUnit

/-- For `0 < lam`, `A * Aᴴ + (lam : 𝕜) • 1` is nonsingular (`IsUnit`). -/
theorem isUnit_self_mul_conjTranspose_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (A * Aᴴ + (lam : 𝕜) • 1) :=
  (posDef_self_mul_conjTranspose_add_smul_one A hlam).isUnit

end TikhonovPosDef

section TikhonovGram

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
private lemma inv_add_smul_one_eq_conjStarAlgAut_diagonal {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (B + (lam : 𝕜) • 1)⁻¹ =
      conjStarAlgAut 𝕜 _ hB.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜))⁻¹) := by
  have hshift : B + (lam : 𝕜) • 1 =
      conjStarAlgAut 𝕜 _ hB.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ ((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜)) := by
    have hdiag : (diagonal fun j ↦ ((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜)) =
        diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) + (lam : 𝕜) • 1 := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp only [diagonal_apply_eq, Function.comp_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.ofReal_add]
      · simp [hij]
    rw [hdiag, map_add, map_smul, map_one, ← hB.isHermitian.spectral_theorem]
  refine inv_eq_right_inv ?_
  rw [hshift, ← map_mul, diagonal_mul_diagonal]
  have hne (j : n) : ((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg j) hlam).ne'
  have hmul : (diagonal fun j ↦ ((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜) *
      (((hB.isHermitian.eigenvalues j + lam : ℝ) : 𝕜))⁻¹) = 1 := by
    rw [← diagonal_one]; exact congrArg diagonal (funext fun j ↦ mul_inv_cancel₀ (hne j))
  rw [hmul, map_one]

open scoped Matrix.Norms.L2Operator in
/-- For every `0 < lam`, the spectral filter matrix `(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)` has
Euclidean operator norm at most `1`. -/
theorem l2_opNorm_inv_add_smul_one_mul_le_one (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    ‖(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)‖ ≤ 1 := by
  let B := Aᴴ * A
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hprod : (B + (lam : 𝕜) • 1)⁻¹ * B =
      conjStarAlgAut 𝕜 _ hB.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ ((((hB.isHermitian.eigenvalues j + lam)⁻¹ *
          hB.isHermitian.eigenvalues j : ℝ) : 𝕜))) := by
    rw [inv_add_smul_one_eq_conjStarAlgAut_diagonal hB hlam]
    conv_lhs => enter [2]; rw [hB.isHermitian.spectral_theorem]
    rw [← map_mul, diagonal_mul_diagonal]
    push_cast
    rfl
  change ‖(B + (lam : 𝕜) • 1)⁻¹ * B‖ ≤ 1
  rw [hprod, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
  have hμ : 0 ≤ hB.isHermitian.eigenvalues j := hB.eigenvalues_nonneg j
  have hpos : 0 < hB.isHermitian.eigenvalues j + lam := add_pos_of_nonneg_of_pos hμ hlam
  rw [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hμ)]
  exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

private lemma tikhonovMatrix_sub_pinv_eq (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    A.tikhonovMatrix lam - A.pinv =
      (-(lam : 𝕜)) • (((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)) *
        (A.pinv * A.pinvᴴ * A.pinv)) := by
  have hdetP : IsUnit (Aᴴ * A + (lam : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hpinv3 : (Aᴴ * A) * (A.pinv * A.pinvᴴ * A.pinv) = A.pinv := by
    calc (Aᴴ * A) * (A.pinv * A.pinvᴴ * A.pinv)
        = (Aᴴ * A * A.pinv) * A.pinvᴴ * A.pinv := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [conjTranspose_mul_self_mul_pinv]
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [← conjTranspose_mul]
      _ = A.pinv * A * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = A.pinv := pinv_mul_self_mul_pinv A
  have hleft : (Aᴴ * A + (lam : 𝕜) • 1) * (A.tikhonovMatrix lam - A.pinv) =
      (-(lam : 𝕜)) • A.pinv := by
    rw [Matrix.mul_sub, tikhonovMatrix, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetP, Matrix.one_mul,
      Matrix.add_mul, conjTranspose_mul_self_mul_pinv, Matrix.smul_mul, Matrix.one_mul,
      sub_add_cancel_left, neg_smul]
  calc A.tikhonovMatrix lam - A.pinv
      = (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * ((-(lam : 𝕜)) • A.pinv) := by
          rw [← hleft, ← Matrix.mul_assoc, nonsing_inv_mul _ hdetP, Matrix.one_mul]
    _ = (-(lam : 𝕜)) • ((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ *
          ((Aᴴ * A) * (A.pinv * A.pinvᴴ * A.pinv))) := by
          rw [Matrix.mul_smul]; exact congrArg _ (congrArg _ hpinv3.symm)
    _ = (-(lam : 𝕜)) • (((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)) *
          (A.pinv * A.pinvᴴ * A.pinv)) := by simp only [Matrix.mul_assoc]

end TikhonovGram

section TikhonovFull

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Tikhonov push-through identity.** For every `0 < lam`,
`A.tikhonovMatrix lam = Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹`. -/
theorem tikhonovMatrix_eq_conjTranspose_mul_inv (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    A.tikhonovMatrix lam = Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹ := by
  have hdetP : IsUnit (Aᴴ * A + (lam : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hdetQ : IsUnit (A * Aᴴ + (lam : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_self_mul_conjTranspose_add_smul_one A hlam)
  have hinter : (Aᴴ * A + (lam : 𝕜) • 1) * Aᴴ = Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1) := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  calc A.tikhonovMatrix lam
      = (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ *
          ((A * Aᴴ + (lam : 𝕜) • 1) * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹) := by
          rw [tikhonovMatrix, mul_nonsing_inv _ hdetQ, Matrix.mul_one]
    _ = ((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A + (lam : 𝕜) • 1)) *
          Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹ := by simp only [Matrix.mul_assoc, hinter]
    _ = Aᴴ * (A * Aᴴ + (lam : 𝕜) • 1)⁻¹ := by rw [nonsing_inv_mul _ hdetP, Matrix.one_mul]

open scoped Matrix.Norms.L2Operator in
/-- For every `0 < lam`, the Tikhonov operator `A.tikhonovMatrix lam` has Euclidean spectral
operator norm bounded by `1 / (2 * √lam)`. -/
theorem l2_opNorm_tikhonovMatrix_le (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    ‖A.tikhonovMatrix lam‖ ≤ 1 / (2 * Real.sqrt lam) := by
  let B := Aᴴ * A
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hinv := inv_add_smul_one_eq_conjStarAlgAut_diagonal hB hlam
  have hTh : (B + (lam : 𝕜) • 1).IsHermitian :=
    (posDef_conjTranspose_mul_self_add_smul_one A hlam).isHermitian
  have hgram' : A.tikhonovMatrix lam * (A.tikhonovMatrix lam)ᴴ =
      (B + (lam : 𝕜) • 1)⁻¹ * B * (B + (lam : 𝕜) • 1)⁻¹ := by
    simp only [tikhonovMatrix, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hTh.eq, B, Matrix.mul_assoc]
  have hsq : ‖A.tikhonovMatrix lam‖ ^ 2 = ‖A.tikhonovMatrix lam * (A.tikhonovMatrix lam)ᴴ‖ := by
    simpa only [l2_opNorm_conjTranspose, conjTranspose_conjTranspose, sq] using
      (l2_opNorm_conjTranspose_mul_self (A.tikhonovMatrix lam)ᴴ).symm
  have hdiag : (B + (lam : 𝕜) • 1)⁻¹ * B * (B + (lam : 𝕜) • 1)⁻¹ =
      conjStarAlgAut 𝕜 _ hB.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ ((((hB.isHermitian.eigenvalues j + lam)⁻¹ *
          hB.isHermitian.eigenvalues j * (hB.isHermitian.eigenvalues j + lam)⁻¹ : ℝ) : 𝕜))) := by
    rw [hinv]
    conv_lhs => enter [1, 2]; rw [hB.isHermitian.spectral_theorem]
    rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    push_cast
    rfl
  have hbound : ‖A.tikhonovMatrix lam * (A.tikhonovMatrix lam)ᴴ‖ ≤ 1 / (4 * lam) := by
    rw [hgram', hdiag, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    set μ := hB.isHermitian.eigenvalues j
    have hμ : 0 ≤ μ := hB.eigenvalues_nonneg j
    have hpos : 0 < μ + lam := add_pos_of_nonneg_of_pos hμ hlam
    rw [RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hμ) (inv_nonneg.mpr hpos.le))]
    calc (μ + lam)⁻¹ * μ * (μ + lam)⁻¹ = μ / (μ + lam) ^ 2 := by field_simp [hpos.ne']
      _ ≤ 1 / (4 * lam) :=
          (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)).mpr
            (by nlinarith [sq_nonneg (μ - lam)])
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans_le (hbound.trans_eq ?_))
  have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne']
  rw [hsqrt]
  ring

/-- First-order optimality equation for the Tikhonov regularized solution: for `0 < lam`,
`x_lam = (A.tikhonovMatrix lam).toEuclideanLin b` satisfies
`Aᴴ.toEuclideanLin (A.toEuclideanLin x_lam - b) + (lam : 𝕜) • x_lam = 0`. -/
theorem tikhonovMatrix_stationary_eq (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ}
    (hlam : 0 < lam) :
    let x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
    Aᴴ.toEuclideanLin (A.toEuclideanLin x_lam - b) + (lam : 𝕜) • x_lam = 0 := by
  intro x_lam
  have hdetP : IsUnit (Aᴴ * A + (lam : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hmul : (Aᴴ * A + (lam : 𝕜) • 1) * A.tikhonovMatrix lam = Aᴴ := by
    rw [tikhonovMatrix, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetP, Matrix.one_mul]
  have hlin : (Aᴴ * A + (lam : 𝕜) • 1).toEuclideanLin x_lam = Aᴴ.toEuclideanLin b := by
    dsimp [x_lam]
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hmul]
  have hexp : (Aᴴ * A + (lam : 𝕜) • 1).toEuclideanLin x_lam =
      Aᴴ.toEuclideanLin (A.toEuclideanLin x_lam) + (lam : 𝕜) • x_lam := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    simp [toEuclideanLin, toLpLin_mul_same, toLpLin_one]
  rw [map_sub, sub_add_eq_add_sub, ← hexp, hlin, sub_self]

/-- **Exact quadratic excess identity for Tikhonov regularization.** For `0 < lam`, setting
`x_lam := (A.tikhonovMatrix lam).toEuclideanLin b`, every `x : EuclideanSpace 𝕜 n` satisfies
`A.tikhonovObjective b lam x - A.tikhonovObjective b lam x_lam =
  ‖A.toEuclideanLin (x - x_lam)‖ ^ 2 + lam * ‖x - x_lam‖ ^ 2`. -/
theorem tikhonovObjective_sub_tikhonovMatrix (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace 𝕜 n) :
    let x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
    A.tikhonovObjective b lam x - A.tikhonovObjective b lam x_lam =
      ‖A.toEuclideanLin (x - x_lam)‖ ^ 2 + lam * ‖x - x_lam‖ ^ 2 := by
  intro x_lam
  set d := x - x_lam
  have hx : x = x_lam + d := (add_sub_cancel x_lam x).symm
  have hstat := tikhonovMatrix_stationary_eq A b hlam
  dsimp only at hstat
  have hre : RCLike.re ⟪A.toEuclideanLin x_lam - b, A.toEuclideanLin d⟫_𝕜 +
      lam * RCLike.re ⟪x_lam, d⟫_𝕜 = 0 := by
    have h0 : ⟪d, Aᴴ.toEuclideanLin (A.toEuclideanLin x_lam - b) + (lam : 𝕜) • x_lam⟫_𝕜 = 0 := by
      rw [hstat, inner_zero_right]
    rw [inner_add_right, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_smul_right] at h0
    have hre0 := congrArg RCLike.re h0
    simp only [map_add, RCLike.re_ofReal_mul, map_zero,
      inner_re_symm (𝕜 := 𝕜) (A.toEuclideanLin d), inner_re_symm (𝕜 := 𝕜) d] at hre0
    exact hre0
  have h1 : ‖A.toEuclideanLin x - b‖ ^ 2 =
      ‖A.toEuclideanLin x_lam - b‖ ^ 2 +
        2 * RCLike.re ⟪A.toEuclideanLin x_lam - b, A.toEuclideanLin d⟫_𝕜 +
        ‖A.toEuclideanLin d‖ ^ 2 := by
    have hsplit : A.toEuclideanLin x - b = (A.toEuclideanLin x_lam - b) + A.toEuclideanLin d := by
      rw [hx, map_add]
      abel
    rw [hsplit, norm_add_sq (𝕜 := 𝕜)]
  have h2 : ‖x‖ ^ 2 = ‖x_lam‖ ^ 2 + 2 * RCLike.re ⟪x_lam, d⟫_𝕜 + ‖d‖ ^ 2 := by
    conv_lhs => rw [hx]
    exact norm_add_sq (𝕜 := 𝕜) x_lam d
  dsimp only [tikhonovObjective]
  rw [h1, h2]
  linarith

/-- For `0 < lam`, `x_lam = (A.tikhonovMatrix lam).toEuclideanLin b` is a global minimizer of
`A.tikhonovObjective b lam` on `EuclideanSpace 𝕜 n`. -/
theorem isLeast_tikhonovObjective (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ}
    (hlam : 0 < lam) :
    IsLeast (Set.range (A.tikhonovObjective b lam))
      (A.tikhonovObjective b lam ((A.tikhonovMatrix lam).toEuclideanLin b)) := by
  refine ⟨⟨(A.tikhonovMatrix lam).toEuclideanLin b, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hid := tikhonovObjective_sub_tikhonovMatrix A b hlam x
  dsimp only at hid
  have hnn : 0 ≤ ‖A.toEuclideanLin (x - (A.tikhonovMatrix lam).toEuclideanLin b)‖ ^ 2 +
      lam * ‖x - (A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 := by positivity
  linarith

/-- **Unique global minimization of the Tikhonov objective.** For `0 < lam`, a vector `x` attains
the minimum value `A.tikhonovObjective b lam x_lam` if and only if
`x = (A.tikhonovMatrix lam).toEuclideanLin b`. -/
theorem tikhonovObjective_eq_iff (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace 𝕜 n) :
    A.tikhonovObjective b lam x =
      A.tikhonovObjective b lam ((A.tikhonovMatrix lam).toEuclideanLin b) ↔
      x = (A.tikhonovMatrix lam).toEuclideanLin b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (A.tikhonovObjective b lam) h⟩
  have hid := tikhonovObjective_sub_tikhonovMatrix A b hlam x
  dsimp only at hid
  rw [heq, sub_self] at hid
  have h1 : 0 ≤ ‖A.toEuclideanLin (x - (A.tikhonovMatrix lam).toEuclideanLin b)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖x - (A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- **Damping norm monotonicity.** For `0 < lam ≤ mu`, the Tikhonov regularized solutions satisfy
`‖(A.tikhonovMatrix mu).toEuclideanLin b‖ ≤ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖`. -/
theorem norm_tikhonovMatrix_toEuclideanLin_anti (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam mu : ℝ} (hlam : 0 < lam) (hle : lam ≤ mu) :
    ‖(A.tikhonovMatrix mu).toEuclideanLin b‖ ≤ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hmu : 0 < mu := hlam.trans hlt
    set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
    set x_mu := (A.tikhonovMatrix mu).toEuclideanLin b
    have hmin_lam : A.tikhonovObjective b lam x_lam ≤ A.tikhonovObjective b lam x_mu :=
      (isLeast_tikhonovObjective A b hlam).2 ⟨x_mu, rfl⟩
    have hmin_mu : A.tikhonovObjective b mu x_mu ≤ A.tikhonovObjective b mu x_lam :=
      (isLeast_tikhonovObjective A b hmu).2 ⟨x_lam, rfl⟩
    dsimp only [tikhonovObjective] at hmin_lam hmin_mu
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

/-- For every `0 < lam`, the Tikhonov solution has Euclidean norm at most that of the minimum-norm
least-squares solution `A.pinv.toEuclideanLin b`. -/
theorem norm_tikhonovMatrix_toEuclideanLin_le_pinv (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ ≤ ‖A.pinv.toEuclideanLin b‖ := by
  set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
  set x₀ := A.pinv.toEuclideanLin b
  have hmin : A.tikhonovObjective b lam x_lam ≤ A.tikhonovObjective b lam x₀ :=
    (isLeast_tikhonovObjective A b hlam).2 ⟨x₀, rfl⟩
  have hls : ‖A.toEuclideanLin x₀ - b‖ ^ 2 ≤ ‖A.toEuclideanLin x_lam - b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (isLeastSquaresSol_pinv A b x_lam) 2
  dsimp only [tikhonovObjective] at hmin
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

open scoped Matrix.Norms.L2Operator in
/-- **Quantitative zero-damping operator error bound.** For every `0 < lam`,
`‖A.tikhonovMatrix lam - A.pinv‖ ≤ lam * ‖A.pinv‖ ^ 3`. -/
theorem l2_opNorm_tikhonovMatrix_sub_pinv_le (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    ‖A.tikhonovMatrix lam - A.pinv‖ ≤ lam * ‖A.pinv‖ ^ 3 := by
  rw [tikhonovMatrix_sub_pinv_eq A hlam, norm_smul, norm_neg, RCLike.norm_ofReal, abs_of_pos hlam]
  have h1 : ‖((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)) * (A.pinv * A.pinvᴴ * A.pinv)‖ ≤
      ‖(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)‖ * ‖A.pinv * A.pinvᴴ * A.pinv‖ :=
    l2_opNorm_mul _ _
  have h2 : ‖A.pinv * A.pinvᴴ * A.pinv‖ ≤ ‖A.pinv‖ ^ 3 :=
    (l2_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans_eq
        (by rw [l2_opNorm_conjTranspose]; ring)
  calc lam * ‖((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)) * (A.pinv * A.pinvᴴ * A.pinv)‖
      ≤ lam * (1 * ‖A.pinv‖ ^ 3) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul (l2_opNorm_inv_add_smul_one_mul_le_one A hlam) h2
              (norm_nonneg _) zero_le_one)) hlam.le
    _ = lam * ‖A.pinv‖ ^ 3 := by ring

/-- **Quantitative zero-damping vector error bound.** For every `0 < lam` and
`b : EuclideanSpace 𝕜 m`,
`‖(A.tikhonovMatrix lam).toEuclideanLin b - A.pinv.toEuclideanLin b‖ ≤
  lam * ‖(A.pinv * A.pinvᴴ * A.pinv).toEuclideanLin b‖`. -/
theorem norm_tikhonovMatrix_toEuclideanLin_sub_pinv_le (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    ‖(A.tikhonovMatrix lam).toEuclideanLin b - A.pinv.toEuclideanLin b‖ ≤
      lam * ‖(A.pinv * A.pinvᴴ * A.pinv).toEuclideanLin b‖ := by
  open scoped Matrix.Norms.L2Operator in
  let F := (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * A)
  let w := (A.pinv * A.pinvᴴ * A.pinv).toEuclideanLin b
  have hvec : (A.tikhonovMatrix lam).toEuclideanLin b - A.pinv.toEuclideanLin b =
      (-(lam : 𝕜)) • F.toEuclideanLin w := by
    rw [← LinearMap.sub_apply, ← map_sub, tikhonovMatrix_sub_pinv_eq A hlam, map_smul,
      LinearMap.smul_apply]
    simp [F, w, toEuclideanLin, toLpLin_mul_same]
  rw [hvec, norm_smul, norm_neg, RCLike.norm_ofReal, abs_of_pos hlam]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  calc ‖F.toEuclideanLin w‖
      ≤ ‖F‖ * ‖w‖ := F.l2_opNorm_mulVec w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right
        (l2_opNorm_inv_add_smul_one_mul_le_one A hlam) (norm_nonneg _)
    _ = ‖w‖ := one_mul _

omit [DecidableEq m] in
/-- As `lam → 0⁺`, `A.tikhonovMatrix lam` converges to `A.pinv` in `Matrix n m 𝕜`. -/
theorem tendsto_tikhonovMatrix_nhdsWithin_zero (A : Matrix m n 𝕜) :
    Tendsto (fun lam : ℝ ↦ A.tikhonovMatrix lam) (𝓝[>] 0) (𝓝 A.pinv) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun lam hlam ↦
      l2_opNorm_tikhonovMatrix_sub_pinv_le A (Set.mem_Ioi.mp hlam)) ?_
  have hcont : Continuous (fun lam : ℝ ↦ lam * ‖A.pinv‖ ^ 3) :=
    continuous_id.mul continuous_const
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `lam → 0⁺`, `(A.tikhonovMatrix lam).toEuclideanLin b` converges to `A.pinv.toEuclideanLin b`
in `EuclideanSpace 𝕜 n`. -/
theorem tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) :
    Tendsto (fun lam : ℝ ↦ (A.tikhonovMatrix lam).toEuclideanLin b)
      (𝓝[>] 0) (𝓝 (A.pinv.toEuclideanLin b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun lam hlam ↦
      norm_tikhonovMatrix_toEuclideanLin_sub_pinv_le A b (Set.mem_Ioi.mp hlam)) ?_
  have hcont : Continuous (fun lam : ℝ ↦ lam * ‖(A.pinv * A.pinvᴴ * A.pinv).toEuclideanLin b‖) :=
    continuous_id.mul continuous_const
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end TikhonovFull

/-! ### Mirsky–Eckart–Young Frobenius and spectral low-rank approximation -/

section EckartYoung

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Eckart–Young Frobenius lower bound.** For every `k : ℕ` and `B : Matrix m n 𝕜` with
`B.rank ≤ k`, `∑_{j ≥ k} σ_j(A) ^ 2 ≤ ‖A - B‖ ^ 2` in the Frobenius norm. -/
theorem sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (A : Matrix m n 𝕜) {B : Matrix m n 𝕜} {k : ℕ} (hB : B.rank ≤ k) :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
      ((toEuclideanLin A).singularValues j) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  calc ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues j) ^ 2
      = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues j - (toEuclideanLin B).singularValues j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hBz : (toEuclideanLin B).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← rank_eq_finrank_range_toEuclideanLin]
            exact hB.trans (Finset.mem_filter.mp hj).2
          rw [hBz, sub_zero]
    _ ≤ ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
          ((toEuclideanLin A).singularValues j - (toEuclideanLin B).singularValues j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ‖A - B‖ ^ 2 := sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B

/-- The *rank-`k` truncated singular-value approximant* `A.truncatedSVD k : Matrix m n 𝕜`,
obtained by composing `A.toEuclideanLin` on the right with the orthogonal projection onto the span
of the first `k` ordered right singular vectors of `A`. -/
noncomputable def truncatedSVD (A : Matrix m n 𝕜) (k : ℕ) : Matrix m n 𝕜 :=
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  Matrix.toEuclideanLin.symm (A.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _))

/-- Definitional formula for `Matrix.truncatedSVD`. -/
theorem truncatedSVD_def (A : Matrix m n 𝕜) (k : ℕ) :
    A.truncatedSVD k =
      let v := A.toEuclideanLin.rightSingularBasis
      let V := v.spanIndices {i | (i : ℕ) < k}
      Matrix.toEuclideanLin.symm (A.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _)) := rfl

/-- The rank-`0` truncated singular-value approximant of any matrix is `0`. -/
@[simp, grind =]
theorem truncatedSVD_zero (A : Matrix m n 𝕜) : A.truncatedSVD 0 = 0 := by
  refine toEuclideanLin.injective ?_
  rw [truncatedSVD_def, map_zero, toEuclideanLin.apply_symm_apply]
  have hempty : {idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) | (idx : ℕ) < 0} = ∅ := by
    ext idx; simp
  rw [hempty, OrthonormalBasis.spanIndices_eq_span, Set.image_empty, Submodule.span_empty]
  ext x; simp

/-- The truncated singular-value approximant `A.truncatedSVD k` has matrix rank at most `k`. -/
theorem rank_truncatedSVD_le (A : Matrix m n 𝕜) (k : ℕ) :
    (A.truncatedSVD k).rank ≤ k := by
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let P : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := V.starProjection.toLinearMap
  have htr : toEuclideanLin (A.truncatedSVD k) = A.toEuclideanLin ∘ₗ P :=
    toEuclideanLin.apply_symm_apply _
  rw [rank_eq_finrank_range_toEuclideanLin, htr, LinearMap.range_comp]
  have hV : LinearMap.range P ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_apply_mem V x
  calc Module.finrank 𝕜 (Submodule.map A.toEuclideanLin (LinearMap.range P))
      ≤ Module.finrank 𝕜 (LinearMap.range P) := Submodule.finrank_map_le _ _
    _ ≤ Module.finrank 𝕜 V := Submodule.finrank_mono hV
    _ = {i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) | (i : ℕ) < k}.ncard :=
        v.finrank_spanIndices_set _
    _ ≤ k := by
        rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, Fin.card_filter_val_lt]
        exact min_le_right _ _

open scoped Matrix.Norms.Frobenius in
/-- **Exact Frobenius attainment for `Matrix.truncatedSVD`.** For every `k : ℕ`, the squared
Frobenius distance from `A` to `A.truncatedSVD k` equals the tail sum of squared singular values
`∑_{j ≥ k} σ_j(A) ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVD_sq (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A - A.truncatedSVD k‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues j) ^ 2 := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let e := EuclideanSpace.basisFun n 𝕜
  let f := EuclideanSpace.basisFun m 𝕜
  have hF : ‖A - A.truncatedSVD k‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin (A - A.truncatedSVD k)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have happly (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖toEuclideanLin (A - A.truncatedSVD k) (v i)‖ ^ 2 =
        if k ≤ (i : ℕ) then L.singularValues i ^ 2 else 0 := by
    rw [map_sub, LinearMap.sub_apply]
    have htr : toEuclideanLin (A.truncatedSVD k) (v i) = L (V.starProjection (v i)) := by
      simp [truncatedSVD, L, V, v]
    rw [htr]
    by_cases hi : (i : ℕ) < k
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi), sub_self,
        norm_zero, zero_pow two_ne_zero,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hi)]
    · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, sub_zero,
        L.norm_apply_rightSingularBasis i, ite_eq_left_iff.mpr fun hle ↦ absurd (not_lt.mp hi) hle]
  simp_rw [happly, ← Finset.sum_filter]
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    hn ▸ Nat.min_le_left _ _
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    exact hj
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective hle h
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have him : (i : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      refine lt_min (hn ▸ i.isLt) (lt_of_not_ge fun hge ↦ hne ?_)
      rw [L.singularValues_of_finrank_le_right (hm ▸ hge), zero_pow two_ne_zero]
    exact ⟨⟨i, him⟩, by simp [hi], hne, by ext; rfl⟩
  · intro _ _ _
    rfl

open scoped Matrix.Norms.L2Operator in
/-- **Simultaneous Euclidean spectral attainment for `Matrix.truncatedSVD`.** For every `k : ℕ`,
the Euclidean spectral operator norm of `A - A.truncatedSVD k` equals
`(toEuclideanLin A).singularValues k`. -/
theorem l2_opNorm_sub_truncatedSVD (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A - A.truncatedSVD k‖ = (toEuclideanLin A).singularValues k := by
  let T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hnn := T.nnnorm_sub_comp_rightSingularBasis_starProjection k
  dsimp only at hnn
  have hdiff : (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - A.truncatedSVD k) =
      T - T ∘L ((T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rightSingularBasis.spanIndices
        {i | (i : ℕ) < k}).starProjection := by
    ext x
    simp [truncatedSVD, T]
  rw [Matrix.l2_opNorm_def, hdiff, ← coe_nnNorm, hnn,
    T.singularValue_eq_linearMap_singularValues k]
  rfl

omit [Fintype m] in
/-- Square-matrix `Matrix.toEuclideanCLM` form of simultaneous spectral attainment: for every
`A : Matrix n n 𝕜` and `k : ℕ`,
`‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (A - A.truncatedSVD k)‖ = (toEuclideanLin A).singularValues k`. -/
theorem norm_toEuclideanCLM_sub_truncatedSVD (A : Matrix n n 𝕜) (k : ℕ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A - A.truncatedSVD k)‖ =
      (toEuclideanLin A).singularValues k := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_sub_truncatedSVD]

/-- **Mirsky–Eckart–Young simultaneous low-rank attainment.** For every `A : Matrix m n 𝕜` and
`k : ℕ`, there exists `B` of rank at most `k` simultaneously attaining both the Frobenius and
Euclidean spectral best rank-`k` approximation errors. -/
theorem exists_rank_le_frobenius_and_l2_opNorm_eq (A : Matrix m n 𝕜) (k : ℕ) :
    ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖A - B‖ ^ 2 = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
          ((toEuclideanLin A).singularValues j) ^ 2) ∧
      (open scoped Matrix.Norms.L2Operator in ‖A - B‖ = (toEuclideanLin A).singularValues k) :=
  ⟨A.truncatedSVD k, A.rank_truncatedSVD_le k,
    A.frobenius_norm_sub_truncatedSVD_sq k, A.l2_opNorm_sub_truncatedSVD k⟩

end EckartYoung

end Matrix
