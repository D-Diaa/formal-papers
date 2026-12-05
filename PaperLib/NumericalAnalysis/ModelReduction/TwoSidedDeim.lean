module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

/-!
# Two-Sided Matrix POD, Two-Sided DEIM, and Hadamard Stencil Compression

Two-sided projection-based model order reduction on `Matrix m n R`: `Matrix.twoSidedLift`,
`Matrix.twoSidedProj`, and `Matrix.twoSidedOrthProj` with Kronecker vectorization, Frobenius best
approximation, Sylvester Galerkin reduction, and accretive/definite congruence stability;
`Matrix.twoSidedDeim` and `Matrix.twoSidedPodDeim` bridged to `Matrix.deimProj`; and elementwise,
Hadamard (`⊙`), and sparse finite-difference stencil compression via `Matrix.deimSelectionMatrix`,
with `Fin 3` non-vacuity and mismatched-Galerkin sharpness witnesses.

## Main declarations

- `Matrix.twoSidedLift`, `Matrix.twoSidedProj`, `Matrix.twoSidedOrthProj`,
  `Matrix.twoSidedLiftLinearMap`, `Matrix.twoSidedProjLinearMap`, `Matrix.vec_twoSidedLift`,
  `Matrix.vec_twoSidedProj`, `Matrix.vec_twoSidedOrthProj`, `Matrix.twoSidedProj_twoSidedLift`,
  `Matrix.twoSidedOrthProj_idem`, `Matrix.trace_transpose_twoSidedLift_mul_twoSidedLift`,
  `Matrix.trace_sub_twoSidedLift_pythagorean`,
  `Matrix.trace_sub_twoSidedOrthProj_add_trace_twoSidedProj`,
  `Matrix.trace_sub_twoSidedOrthProj_le`, `Matrix.trace_sub_twoSidedLift_eq_iff`.
- `Matrix.twoSidedProj_sylvester_add`, `Matrix.twoSidedProj_sylvester_add_transpose`,
  `Matrix.twoSidedProj_sylvesterAddLinearMap`, `Matrix.IsAccretive.transpose_mul_mul_same`,
  `Matrix.IsStrictlyAccretive.transpose_mul_mul_same`,
  `Matrix.PosSemidef.transpose_mul_mul_same_real`,
  `Matrix.PosDef.transpose_mul_mul_same_of_transpose_mul_self`,
  `Matrix.existsUnique_twoSidedGalerkin_sylvesterAdd_left`,
  `Matrix.existsUnique_twoSidedGalerkin_sylvesterAdd_right`.
- `Matrix.twoSidedDeim`, `Matrix.twoSidedDeim_eq_deimProj_mul_transpose`,
  `Matrix.vec_twoSidedDeim`, `Matrix.twoSidedDeim_idem`, `Matrix.twoSidedDeim_mul_transpose`,
  `Matrix.transpose_mul_twoSidedDeim_mul`, `Matrix.twoSidedPodDeim`,
  `Matrix.twoSidedPodDeim_eq_offline_mul`, `Matrix.twoSidedPodDeim_eq_twoSidedLift`.
- `Matrix.mul_deimSelectionMatrix`, `Matrix.transpose_deimSelectionMatrix_mul_deimSelectionMatrix`,
  `Matrix.transpose_deimSelectionMatrix_mul_map_mul`, `Matrix.hadamard_mul_deimSelectionMatrix`,
  `Matrix.transpose_deimSelectionMatrix_mul_hadamard`,
  `Matrix.transpose_deimSelectionMatrix_mul_hadamard_mul`,
  `Matrix.stencil_sum_mul_hadamard_mul_deimSelectionMatrix`,
  `Matrix.twoPointStencil_hadamard_sq_twoSidedLift`,
  `Matrix.twoPointStencil_map_abs_hadamard_twoSidedLift`,
  `Matrix.twoSidedPodDeim_twoPointStencil_hadamard_sq`,
  `Matrix.twoSidedPodDeim_twoPointStencil_map_abs_hadamard`.
- `Matrix.twoSidedDeim_witness_fin_three`, `Matrix.twoSidedGalerkin_mismatched_witness_fin_three`.
-/

public section

open scoped Matrix Kronecker

namespace Matrix

/-! ### 1. Two-Sided Matrix POD, Kronecker Vectorization, and Frobenius Best Approximation -/

section TwoSidedLiftDefs
variable {m n k_l k_r R : Type*} [Fintype k_l] [Fintype k_r]

section Semiring
variable [Semiring R]

/-- Two-sided matrix lift $\mathcal{L}_{U_l, U_r}(\widehat{X}) = U_l \widehat{X} U_r^{\mathsf{T}}$.
-/
def twoSidedLift (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X_hat : Matrix k_l k_r R) :
    Matrix m n R := U_l * X_hat * U_rᵀ

/-- Unfolded definition of `Matrix.twoSidedLift`. -/
theorem twoSidedLift_def (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X_hat : Matrix k_l k_r R) :
    twoSidedLift U_l U_r X_hat = U_l * X_hat * U_rᵀ := by rfl

@[simp, grind =] theorem twoSidedLift_apply (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X_hat : Matrix k_l k_r R) (i : m) (j : n) :
    twoSidedLift U_l U_r X_hat i j = ∑ b : k_r, (∑ a : k_l, U_l i a * X_hat a b) * U_r j b := by
  simp [twoSidedLift_def, Matrix.mul_apply]

@[simp, grind =] theorem twoSidedLift_zero (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    twoSidedLift U_l U_r 0 = 0 := by simp [twoSidedLift_def]

@[simp, grind =] theorem twoSidedLift_add (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X_hat Y_hat : Matrix k_l k_r R) :
    twoSidedLift U_l U_r (X_hat + Y_hat) =
      twoSidedLift U_l U_r X_hat + twoSidedLift U_l U_r Y_hat := by
  simp [twoSidedLift_def, Matrix.mul_add, Matrix.add_mul]
end Semiring

@[simp, grind =] theorem twoSidedLift_sub [Ring R] (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X_hat Y_hat : Matrix k_l k_r R) :
    twoSidedLift U_l U_r (X_hat - Y_hat) =
      twoSidedLift U_l U_r X_hat - twoSidedLift U_l U_r Y_hat := by
  simp [twoSidedLift_def, Matrix.mul_sub, Matrix.sub_mul]

section CommSemiring
variable [CommSemiring R]

@[simp, grind =] theorem twoSidedLift_smul (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (c : R)
    (X_hat : Matrix k_l k_r R) :
    twoSidedLift U_l U_r (c • X_hat) = c • twoSidedLift U_l U_r X_hat := by simp [twoSidedLift_def]

/-- `Matrix.twoSidedLift` bundled as an `R`-linear map `Matrix k_l k_r R →ₗ[R] Matrix m n R`. -/
def twoSidedLiftLinearMap (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    Matrix k_l k_r R →ₗ[R] Matrix m n R where
  toFun := twoSidedLift U_l U_r
  map_add' := twoSidedLift_add U_l U_r
  map_smul' := twoSidedLift_smul U_l U_r

/-- Unfolded definition of `Matrix.twoSidedLiftLinearMap`. -/
theorem twoSidedLiftLinearMap_def (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    twoSidedLiftLinearMap U_l U_r =
      { toFun := twoSidedLift U_l U_r, map_add' := twoSidedLift_add U_l U_r,
        map_smul' := twoSidedLift_smul U_l U_r } := by rfl

@[simp, grind =] theorem twoSidedLiftLinearMap_apply (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X_hat : Matrix k_l k_r R) :
    twoSidedLiftLinearMap U_l U_r X_hat = twoSidedLift U_l U_r X_hat := by rfl

/-- Transpose duality for `Matrix.twoSidedLift`. -/
@[simp, grind =] theorem transpose_twoSidedLift (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X_hat : Matrix k_l k_r R) :
    (twoSidedLift U_l U_r X_hat)ᵀ = twoSidedLift U_r U_l X_hatᵀ := by
  simp only [twoSidedLift_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Kronecker vectorization of `Matrix.twoSidedLift`. -/
theorem vec_twoSidedLift (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X_hat : Matrix k_l k_r R) :
    (twoSidedLift U_l U_r X_hat).vec = (U_r ⊗ₖ U_l) *ᵥ X_hat.vec := by
  rw [twoSidedLift_def, ← kronecker_mulVec_vec]
end CommSemiring
end TwoSidedLiftDefs

section TwoSidedProjDefs
variable {m n k_l k_r R : Type*} [Fintype m] [Fintype n]

section Semiring
variable [Semiring R]

/-- Two-sided matrix projection $\mathcal{P}_{U_l, U_r}(X) = U_l^{\mathsf{T}} X U_r$. -/
def twoSidedProj (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X : Matrix m n R) :
    Matrix k_l k_r R := U_lᵀ * X * U_r

/-- Unfolded definition of `Matrix.twoSidedProj`. -/
theorem twoSidedProj_def (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X : Matrix m n R) :
    twoSidedProj U_l U_r X = U_lᵀ * X * U_r := by rfl

@[simp, grind =] theorem twoSidedProj_apply (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X : Matrix m n R) (a : k_l) (b : k_r) :
    twoSidedProj U_l U_r X a b = ∑ j : n, (∑ i : m, U_l i a * X i j) * U_r j b := by
  simp [twoSidedProj_def, Matrix.mul_apply]

@[simp, grind =] theorem twoSidedProj_zero (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    twoSidedProj U_l U_r 0 = 0 := by simp [twoSidedProj_def]

@[simp, grind =] theorem twoSidedProj_add (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X Y : Matrix m n R) :
    twoSidedProj U_l U_r (X + Y) = twoSidedProj U_l U_r X + twoSidedProj U_l U_r Y := by
  simp [twoSidedProj_def, Matrix.mul_add, Matrix.add_mul]

/-- Two-sided ambient projector
$\Pi_{U_l, U_r}(X) = (U_l U_l^{\mathsf{T}}) X (U_r U_r^{\mathsf{T}})$. -/
def twoSidedOrthProj [Fintype k_l] [Fintype k_r] (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X : Matrix m n R) : Matrix m n R := (U_l * U_lᵀ) * X * (U_r * U_rᵀ)

/-- Unfolded definition of `Matrix.twoSidedOrthProj`. -/
theorem twoSidedOrthProj_def [Fintype k_l] [Fintype k_r] (U_l : Matrix m k_l R)
    (U_r : Matrix n k_r R) (X : Matrix m n R) :
    twoSidedOrthProj U_l U_r X = (U_l * U_lᵀ) * X * (U_r * U_rᵀ) := by rfl

/-- Factorization of `Matrix.twoSidedOrthProj` as `twoSidedLift` composed with `twoSidedProj`. -/
theorem twoSidedOrthProj_eq_twoSidedLift_twoSidedProj [Fintype k_l] [Fintype k_r]
    (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X : Matrix m n R) :
    twoSidedOrthProj U_l U_r X = twoSidedLift U_l U_r (twoSidedProj U_l U_r X) := by
  simp only [twoSidedOrthProj_def, twoSidedLift_def, twoSidedProj_def, Matrix.mul_assoc]
end Semiring

@[simp, grind =] theorem twoSidedProj_sub [Ring R] (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X Y : Matrix m n R) :
    twoSidedProj U_l U_r (X - Y) = twoSidedProj U_l U_r X - twoSidedProj U_l U_r Y := by
  simp [twoSidedProj_def, Matrix.mul_sub, Matrix.sub_mul]

section CommSemiring
variable [CommSemiring R]

@[simp, grind =] theorem twoSidedProj_smul (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (c : R)
    (X : Matrix m n R) :
    twoSidedProj U_l U_r (c • X) = c • twoSidedProj U_l U_r X := by simp [twoSidedProj_def]

/-- `Matrix.twoSidedProj` bundled as an `R`-linear map `Matrix m n R →ₗ[R] Matrix k_l k_r R`. -/
def twoSidedProjLinearMap (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    Matrix m n R →ₗ[R] Matrix k_l k_r R where
  toFun := twoSidedProj U_l U_r
  map_add' := twoSidedProj_add U_l U_r
  map_smul' := twoSidedProj_smul U_l U_r

/-- Unfolded definition of `Matrix.twoSidedProjLinearMap`. -/
theorem twoSidedProjLinearMap_def (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) :
    twoSidedProjLinearMap U_l U_r =
      { toFun := twoSidedProj U_l U_r, map_add' := twoSidedProj_add U_l U_r,
        map_smul' := twoSidedProj_smul U_l U_r } := by rfl

@[simp, grind =] theorem twoSidedProjLinearMap_apply (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X : Matrix m n R) : twoSidedProjLinearMap U_l U_r X = twoSidedProj U_l U_r X := by rfl

/-- Transpose duality for `Matrix.twoSidedProj`. -/
@[simp, grind =] theorem transpose_twoSidedProj (U_l : Matrix m k_l R) (U_r : Matrix n k_r R)
    (X : Matrix m n R) : (twoSidedProj U_l U_r X)ᵀ = twoSidedProj U_r U_l Xᵀ := by
  simp only [twoSidedProj_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Transpose duality for `Matrix.twoSidedOrthProj`. -/
@[simp, grind =] theorem transpose_twoSidedOrthProj [Fintype k_l] [Fintype k_r]
    (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X : Matrix m n R) :
    (twoSidedOrthProj U_l U_r X)ᵀ = twoSidedOrthProj U_r U_l Xᵀ := by
  rw [twoSidedOrthProj_eq_twoSidedLift_twoSidedProj, transpose_twoSidedLift, transpose_twoSidedProj,
    ← twoSidedOrthProj_eq_twoSidedLift_twoSidedProj]

/-- Frobenius trace adjointness between `Matrix.twoSidedLift` and `Matrix.twoSidedProj`. -/
theorem trace_transpose_twoSidedLift_mul [Fintype k_l] [Fintype k_r] (U_l : Matrix m k_l R)
    (U_r : Matrix n k_r R) (X_hat : Matrix k_l k_r R) (Y : Matrix m n R) :
    ((twoSidedLift U_l U_r X_hat)ᵀ * Y).trace = (X_hatᵀ * twoSidedProj U_l U_r Y).trace := by
  calc ((twoSidedLift U_l U_r X_hat)ᵀ * Y).trace
      = (U_r * (X_hatᵀ * U_lᵀ * Y)).trace := by
        simp only [twoSidedLift_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = ((X_hatᵀ * U_lᵀ * Y) * U_r).trace := trace_mul_comm _ _
    _ = (X_hatᵀ * twoSidedProj U_l U_r Y).trace := by simp only [twoSidedProj_def, Matrix.mul_assoc]

private lemma trace_transpose_mul_twoSidedLift [Fintype k_l] [Fintype k_r] (U_l : Matrix m k_l R)
    (U_r : Matrix n k_r R) (Y : Matrix m n R) (X_hat : Matrix k_l k_r R) :
    (Yᵀ * twoSidedLift U_l U_r X_hat).trace = ((twoSidedProj U_l U_r Y)ᵀ * X_hat).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose, trace_transpose_twoSidedLift_mul,
    ← trace_transpose, transpose_mul, transpose_transpose]

/-- Kronecker vectorization of `Matrix.twoSidedProj`. -/
theorem vec_twoSidedProj (U_l : Matrix m k_l R) (U_r : Matrix n k_r R) (X : Matrix m n R) :
    (twoSidedProj U_l U_r X).vec = (U_rᵀ ⊗ₖ U_lᵀ) *ᵥ X.vec :=
  (kronecker_mulVec_vec U_lᵀ X U_rᵀ).symm

/-- Kronecker vectorization of `Matrix.twoSidedOrthProj`. -/
theorem vec_twoSidedOrthProj [Fintype k_l] [Fintype k_r] (U_l : Matrix m k_l R)
    (U_r : Matrix n k_r R) (X : Matrix m n R) :
    (twoSidedOrthProj U_l U_r X).vec = ((U_r * U_rᵀ) ⊗ₖ (U_l * U_lᵀ)) *ᵥ X.vec := by
  symm; rw [kronecker_mulVec_vec, transpose_mul, transpose_transpose, twoSidedOrthProj_def]
end CommSemiring
end TwoSidedProjDefs

section TwoSidedPodOrthonormal
variable {m n k_l k_r R : Type*} [Fintype m] [Fintype n]

/-- Surjectivity of `Matrix.twoSidedProj` under orthonormal columns. -/
theorem twoSidedProj_surjective [Finite k_l] [Finite k_r] [Semiring R] [DecidableEq k_l]
    [DecidableEq k_r] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1)
    (hUr : U_rᵀ * U_r = 1) : Function.Surjective (twoSidedProj U_l U_r) := by
  have := Fintype.ofFinite k_l; have := Fintype.ofFinite k_r
  refine fun X_hat ↦ ⟨twoSidedLift U_l U_r X_hat, ?_⟩
  calc twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat)
      = (U_lᵀ * U_l) * X_hat * (U_rᵀ * U_r) := by
        simp only [twoSidedProj_def, twoSidedLift_def, Matrix.mul_assoc]
    _ = X_hat := by rw [hUl, hUr, Matrix.one_mul, Matrix.mul_one]

variable [Fintype k_l] [Fintype k_r] [DecidableEq k_l] [DecidableEq k_r]

/-- Left-inverse retraction `twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat) = X_hat` when
$U_l^{\mathsf{T}} U_l = I_{k_l}$ and $U_r^{\mathsf{T}} U_r = I_{k_r}$. -/
theorem twoSidedProj_twoSidedLift [Semiring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat) = X_hat := by
  calc twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat)
      = (U_lᵀ * U_l) * X_hat * (U_rᵀ * U_r) := by
        simp only [twoSidedProj_def, twoSidedLift_def, Matrix.mul_assoc]
    _ = X_hat := by rw [hUl, hUr, Matrix.one_mul, Matrix.mul_one]

/-- Injectivity of `Matrix.twoSidedLift` under orthonormal columns. -/
theorem twoSidedLift_injective [Semiring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) : Function.Injective (twoSidedLift U_l U_r) :=
  Function.LeftInverse.injective (twoSidedProj_twoSidedLift hUl hUr)

/-- Range exactness of `Matrix.twoSidedOrthProj` on `Matrix.twoSidedLift`. -/
theorem twoSidedOrthProj_twoSidedLift [Semiring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X_hat : Matrix k_l k_r R) :
    twoSidedOrthProj U_l U_r (twoSidedLift U_l U_r X_hat) = twoSidedLift U_l U_r X_hat := by
  rw [twoSidedOrthProj_eq_twoSidedLift_twoSidedProj, twoSidedProj_twoSidedLift hUl hUr]

/-- Invariance of `Matrix.twoSidedProj` after applying `Matrix.twoSidedOrthProj`. -/
theorem twoSidedProj_twoSidedOrthProj [Semiring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n R) :
    twoSidedProj U_l U_r (twoSidedOrthProj U_l U_r X) = twoSidedProj U_l U_r X := by
  rw [twoSidedOrthProj_eq_twoSidedLift_twoSidedProj, twoSidedProj_twoSidedLift hUl hUr]

/-- Idempotence of `Matrix.twoSidedOrthProj` under orthonormal columns. -/
theorem twoSidedOrthProj_idem [Semiring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n R) :
    twoSidedOrthProj U_l U_r (twoSidedOrthProj U_l U_r X) = twoSidedOrthProj U_l U_r X := by
  rw [twoSidedOrthProj_eq_twoSidedLift_twoSidedProj, twoSidedProj_twoSidedOrthProj hUl hUr,
    ← twoSidedOrthProj_eq_twoSidedLift_twoSidedProj]

/-- Galerkin orthogonality of the projection residual $X - \Pi_{U_l, U_r}(X)$. -/
theorem twoSidedProj_sub_twoSidedOrthProj [Ring R] {U_l : Matrix m k_l R} {U_r : Matrix n k_r R}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n R) :
    twoSidedProj U_l U_r (X - twoSidedOrthProj U_l U_r X) = 0 := by
  rw [twoSidedProj_sub, twoSidedProj_twoSidedOrthProj hUl hUr, sub_self]

/-- **Frobenius inner-product preservation** under orthonormal columns. -/
theorem trace_transpose_twoSidedLift_mul_twoSidedLift [CommSemiring R] {U_l : Matrix m k_l R}
    {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1)
    (X_hat Y_hat : Matrix k_l k_r R) :
    ((twoSidedLift U_l U_r X_hat)ᵀ * twoSidedLift U_l U_r Y_hat).trace =
      (X_hatᵀ * Y_hat).trace := by
  rw [trace_transpose_twoSidedLift_mul, twoSidedProj_twoSidedLift hUl hUr]

/-- **Shifted Pythagorean error decomposition** over any commutative ring `R`. -/
theorem trace_sub_twoSidedLift_pythagorean [CommRing R] {U_l : Matrix m k_l R}
    {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1)
    (X : Matrix m n R) (M : Matrix k_l k_r R) :
    ((X - twoSidedLift U_l U_r M)ᵀ * (X - twoSidedLift U_l U_r M)).trace =
      ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace +
        ((twoSidedProj U_l U_r X - M)ᵀ * (twoSidedProj U_l U_r X - M)).trace := by
  let E : Matrix m n R := X - twoSidedOrthProj U_l U_r X
  let D : Matrix k_l k_r R := twoSidedProj U_l U_r X - M
  have hsplit : X - twoSidedLift U_l U_r M = E + twoSidedLift U_l U_r D := by
    simp only [E, D, twoSidedLift_sub, ← twoSidedOrthProj_eq_twoSidedLift_twoSidedProj]; abel
  have hPE : twoSidedProj U_l U_r E = 0 := twoSidedProj_sub_twoSidedOrthProj hUl hUr X
  have hcross1 : (Eᵀ * twoSidedLift U_l U_r D).trace = 0 := by
    rw [trace_transpose_mul_twoSidedLift, hPE, transpose_zero, Matrix.zero_mul, trace_zero]
  have hcross2 : ((twoSidedLift U_l U_r D)ᵀ * E).trace = 0 := by
    rw [trace_transpose_twoSidedLift_mul, hPE, Matrix.mul_zero, trace_zero]
  rw [hsplit, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, hcross1, hcross2, add_zero, zero_add,
    trace_transpose_twoSidedLift_mul_twoSidedLift hUl hUr]

/-- **Pythagorean Frobenius energy decomposition**. -/
theorem trace_sub_twoSidedOrthProj_add_trace_twoSidedProj [CommRing R] {U_l : Matrix m k_l R}
    {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n R) :
    ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace +
        ((twoSidedProj U_l U_r X)ᵀ * twoSidedProj U_l U_r X).trace = (Xᵀ * X).trace := by
  simpa using (trace_sub_twoSidedLift_pythagorean hUl hUr X 0).symm

private lemma trace_transpose_mul_self_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (Z : Matrix p q ℝ) : 0 ≤ (Zᵀ * Z).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (Z i j)

private lemma trace_transpose_mul_self_eq_zero_iff {p q : Type*} [Fintype p] [Fintype q]
    {Z : Matrix p q ℝ} : (Zᵀ * Z).trace = 0 ↔ Z = 0 := by
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply] at htr
  have hall : ∀ j : q, ∑ i : p, Z i j * Z i j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (Z i b)).mp htr j (Finset.mem_univ j)
  ext i j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    mul_self_nonneg (Z a j)).mp (hall j) i (Finset.mem_univ i))

/-- **Frobenius best-approximation optimality of `Matrix.twoSidedOrthProj` over `ℝ`**. -/
theorem trace_sub_twoSidedOrthProj_le {U_l : Matrix m k_l ℝ} {U_r : Matrix n k_r ℝ}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n ℝ) (M : Matrix k_l k_r ℝ) :
    ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace ≤
      ((X - twoSidedLift U_l U_r M)ᵀ * (X - twoSidedLift U_l U_r M)).trace := by
  rw [trace_sub_twoSidedLift_pythagorean hUl hUr X M]
  exact le_add_of_nonneg_right (trace_transpose_mul_self_nonneg _)

/-- **Uniqueness of the two-sided Frobenius best approximant**. -/
theorem trace_sub_twoSidedLift_eq_iff {U_l : Matrix m k_l ℝ} {U_r : Matrix n k_r ℝ}
    (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1) (X : Matrix m n ℝ) (M : Matrix k_l k_r ℝ) :
    ((X - twoSidedLift U_l U_r M)ᵀ * (X - twoSidedLift U_l U_r M)).trace =
      ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace ↔
      M = twoSidedProj U_l U_r X := by
  rw [trace_sub_twoSidedLift_pythagorean hUl hUr X M, add_eq_left,
    trace_transpose_mul_self_eq_zero_iff, sub_eq_zero, eq_comm]
end TwoSidedPodOrthonormal

section TwoSidedSylvester
variable {m n k_l k_r R : Type*} [Fintype m] [Fintype n] [Fintype k_l] [Fintype k_r]

/-- Exact two-sided Galerkin projection of a left linear term when $U_r^{\mathsf{T}} U_r = 1$. -/
theorem twoSidedProj_mul_left_twoSidedLift [Semiring R] [DecidableEq k_r] (U_l : Matrix m k_l R)
    {U_r : Matrix n k_r R} (hUr : U_rᵀ * U_r = 1) (A₁ : Matrix m m R) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat) = (U_lᵀ * A₁ * U_l) * X_hat := by
  calc twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat)
      = (U_lᵀ * A₁ * U_l) * X_hat * (U_rᵀ * U_r) := by
        simp only [twoSidedProj_def, twoSidedLift_def, Matrix.mul_assoc]
    _ = (U_lᵀ * A₁ * U_l) * X_hat := by rw [hUr, Matrix.mul_one]

/-- Exact two-sided Galerkin projection of a right linear term when $U_l^{\mathsf{T}} U_l = 1$. -/
theorem twoSidedProj_twoSidedLift_mul_right [Semiring R] [DecidableEq k_l] {U_l : Matrix m k_l R}
    (hUl : U_lᵀ * U_l = 1) (U_r : Matrix n k_r R) (A₂ : Matrix n n R) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat * A₂) = X_hat * (U_rᵀ * A₂ * U_r) := by
  calc twoSidedProj U_l U_r (twoSidedLift U_l U_r X_hat * A₂)
      = (U_lᵀ * U_l) * X_hat * (U_rᵀ * A₂ * U_r) := by
        simp only [twoSidedProj_def, twoSidedLift_def, Matrix.mul_assoc]
    _ = X_hat * (U_rᵀ * A₂ * U_r) := by rw [hUl, Matrix.one_mul]

/-- **Exact two-sided Galerkin projection of Sylvester linear terms**. -/
theorem twoSidedProj_sylvester_add [Semiring R] [DecidableEq k_l] [DecidableEq k_r]
    {U_l : Matrix m k_l R} {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1)
    (A₁ : Matrix m m R) (A₂ : Matrix n n R) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat + twoSidedLift U_l U_r X_hat * A₂) =
      (U_lᵀ * A₁ * U_l) * X_hat + X_hat * (U_rᵀ * A₂ * U_r) := by
  rw [twoSidedProj_add, twoSidedProj_mul_left_twoSidedLift U_l hUr,
    twoSidedProj_twoSidedLift_mul_right hUl U_r]

/-- **Exact two-sided Galerkin projection of transposed-right Sylvester terms**. -/
theorem twoSidedProj_sylvester_add_transpose [CommSemiring R] [DecidableEq k_l] [DecidableEq k_r]
    {U_l : Matrix m k_l R} {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1)
    (A₁ : Matrix m m R) (A₂ : Matrix n n R) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat + twoSidedLift U_l U_r X_hat * A₂ᵀ) =
      (U_lᵀ * A₁ * U_l) * X_hat + X_hat * (U_rᵀ * A₂ * U_r)ᵀ := by
  rw [twoSidedProj_sylvester_add hUl hUr]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Intertwining of `Matrix.sylvesterAddLinearMap` with `twoSidedLift` and `twoSidedProj`. -/
theorem twoSidedProj_sylvesterAddLinearMap [CommSemiring R] [DecidableEq k_l] [DecidableEq k_r]
    {U_l : Matrix m k_l R} {U_r : Matrix n k_r R} (hUl : U_lᵀ * U_l = 1) (hUr : U_rᵀ * U_r = 1)
    (A₁ : Matrix m m R) (A₂ : Matrix n n R) (X_hat : Matrix k_l k_r R) :
    twoSidedProj U_l U_r (sylvesterAddLinearMap A₁ A₂ (twoSidedLift U_l U_r X_hat)) =
      sylvesterAddLinearMap (U_lᵀ * A₁ * U_l) (U_rᵀ * A₂ * U_r) X_hat := by
  simpa only [sylvesterAddLinearMap_apply] using
    twoSidedProj_sylvester_add_transpose hUl hUr A₁ A₂ X_hat
end TwoSidedSylvester

section TwoSidedCongruence
variable {m n k k_l k_r R : Type*} [Fintype m]

private lemma mulVec_injective_of_transpose_mul_self [Fintype k] [DecidableEq k] [Semiring R]
    {U : Matrix m k R} (hU : Uᵀ * U = 1) : Function.Injective U.mulVec := fun v w hvw ↦ by
  simpa only [mulVec_mulVec, hU, one_mulVec] using congrArg (Uᵀ *ᵥ ·) hvw

private lemma dotProduct_transpose_mul_mul_mulVec [Fintype k] (A : Matrix m m ℝ)
    (U : Matrix m k ℝ) (v : k → ℝ) :
    v ⬝ᵥ ((Uᵀ * A * U) *ᵥ v) = (U *ᵥ v) ⬝ᵥ (A *ᵥ (U *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Congruence $U^{\mathsf{T}} A U$ preserves `Matrix.IsAccretive` over `ℝ` for every `U`. -/
theorem IsAccretive.transpose_mul_mul_same [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.IsAccretive) (U : Matrix m k ℝ) : (Uᵀ * A * U).IsAccretive := by
  rw [isAccretive_real_iff_dotProduct] at hA ⊢
  intro v; rw [dotProduct_transpose_mul_mul_mulVec]; exact hA (U *ᵥ v)

/-- Congruence $U^{\mathsf{T}} A U$ preserves `Matrix.IsStrictlyAccretive` when `Uᵀ * U = 1`. -/
theorem IsStrictlyAccretive.transpose_mul_mul_same [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.IsStrictlyAccretive) {U : Matrix m k ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * A * U).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct] at hA ⊢
  intro v hv; rw [dotProduct_transpose_mul_mul_mulVec]
  exact hA (U *ᵥ v) fun h0 ↦
    hv (mulVec_injective_of_transpose_mul_self hU (h0.trans (mulVec_zero U).symm))

/-- Congruence $U^{\mathsf{T}} A U$ preserves `Matrix.PosSemidef` over `ℝ` for every `U`. -/
theorem PosSemidef.transpose_mul_mul_same_real [Finite k] {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (U : Matrix m k ℝ) : (Uᵀ * A * U).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U

/-- Congruence $U^{\mathsf{T}} A U$ preserves `Matrix.PosDef` over `ℝ` when `Uᵀ * U = 1`. -/
theorem PosDef.transpose_mul_mul_same_of_transpose_mul_self [Finite k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.PosDef) {U : Matrix m k ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * A * U).PosDef := by
  have := Fintype.ofFinite k
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (mulVec_injective_of_transpose_mul_self hU)

/-- **Unique solvability of reduced left-strictly-accretive Sylvester equations**. -/
theorem existsUnique_twoSidedGalerkin_sylvesterAdd_left [Fintype n] [Fintype k_l] [Fintype k_r]
    [DecidableEq m] [DecidableEq n] [DecidableEq k_l] {A₁ : Matrix m m ℝ} {A₂ : Matrix n n ℝ}
    {U_l : Matrix m k_l ℝ} (U_r : Matrix n k_r ℝ) (hUl : U_lᵀ * U_l = 1)
    (hA₁ : A₁.IsStrictlyAccretive) (hA₂ : A₂.IsAccretive) (F_hat : Matrix k_l k_r ℝ) :
    ∃! X_hat : Matrix k_l k_r ℝ,
      (U_lᵀ * A₁ * U_l) * X_hat + X_hat * (U_rᵀ * A₂ * U_r)ᵀ = F_hat := by
  classical
  exact existsUnique_sylvesterAdd_of_isStrictlyAccretive_left
    (hA₁.transpose_mul_mul_same hUl) (hA₂.transpose_mul_mul_same U_r) F_hat

/-- **Unique solvability of reduced right-strictly-accretive Sylvester equations**. -/
theorem existsUnique_twoSidedGalerkin_sylvesterAdd_right [Fintype n] [Fintype k_l] [Fintype k_r]
    [DecidableEq m] [DecidableEq n] [DecidableEq k_r] {A₁ : Matrix m m ℝ} {A₂ : Matrix n n ℝ}
    (U_l : Matrix m k_l ℝ) {U_r : Matrix n k_r ℝ} (hUr : U_rᵀ * U_r = 1)
    (hA₁ : A₁.IsAccretive) (hA₂ : A₂.IsStrictlyAccretive) (F_hat : Matrix k_l k_r ℝ) :
    ∃! X_hat : Matrix k_l k_r ℝ,
      (U_lᵀ * A₁ * U_l) * X_hat + X_hat * (U_rᵀ * A₂ * U_r)ᵀ = F_hat := by
  classical
  exact existsUnique_sylvesterAdd_of_isStrictlyAccretive_right
    (hA₁.transpose_mul_mul_same U_l) (hA₂.transpose_mul_mul_same hUr) F_hat
end TwoSidedCongruence

/-! ### 2. Two-Sided DEIM (`2S-DEIM` and `2S-POD-DEIM`) -/

section TwoSidedDeim
variable {m n k_l k_r p_l p_r : Type*} [Fintype m] [Fintype n] [Fintype p_l] [Fintype p_r]
  [DecidableEq p_l] [DecidableEq p_r]

/-- **Two-Sided DEIM operator (`2S-DEIM`)**:
$\Phi_l (D_l^{\mathsf{T}} \Phi_l)^{-1} D_l^{\mathsf{T}} Y D_r (\Phi_r^{\mathsf{T}} D_r)^{-1}
\Phi_r^{\mathsf{T}}$. -/
noncomputable def twoSidedDeim (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Φ_l * (D_lᵀ * Φ_l)⁻¹ * D_lᵀ * Y * D_r * (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ

/-- Unfolded definition of `Matrix.twoSidedDeim`. -/
theorem twoSidedDeim_def (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r Y =
      Φ_l * (D_lᵀ * Φ_l)⁻¹ * D_lᵀ * Y * D_r * (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ := by rfl

/-- **Exact bridge to one-sided DEIM oblique projectors**:
`twoSidedDeim Φ_l D_l Φ_r D_r Y = deimProj Φ_l D_l * Y * (deimProj Φ_r D_r)ᵀ`. -/
theorem twoSidedDeim_eq_deimProj_mul_transpose (Φ_l D_l : Matrix m p_l ℝ)
    (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r Y = deimProj Φ_l D_l * Y * (deimProj Φ_r D_r)ᵀ := by
  have htr : (deimProj Φ_r D_r)ᵀ = D_r * (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ := by
    calc (deimProj Φ_r D_r)ᵀ
        = D_r * ((D_rᵀ * Φ_r)ᵀ)⁻¹ * Φ_rᵀ := by
          simp only [deimProj_def, transpose_mul, transpose_transpose, transpose_nonsing_inv,
            Matrix.mul_assoc]
      _ = D_r * (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ := by rw [transpose_mul, transpose_transpose]
  rw [twoSidedDeim_def, deimProj_def, htr]; simp only [Matrix.mul_assoc]

/-- Representation of `Matrix.twoSidedDeim` as a `Matrix.twoSidedLift` along `Φ_l` and `Φ_r`. -/
theorem twoSidedDeim_eq_twoSidedLift (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r Y =
      twoSidedLift Φ_l Φ_r ((D_lᵀ * Φ_l)⁻¹ * (D_lᵀ * Y * D_r) * (Φ_rᵀ * D_r)⁻¹) := by
  simp only [twoSidedDeim_def, twoSidedLift_def, Matrix.mul_assoc]

@[simp, grind =] theorem twoSidedDeim_zero (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r 0 = 0 := by simp [twoSidedDeim_eq_deimProj_mul_transpose]

@[simp, grind =] theorem twoSidedDeim_add (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (X Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (X + Y) =
      twoSidedDeim Φ_l D_l Φ_r D_r X + twoSidedDeim Φ_l D_l Φ_r D_r Y := by
  simp [twoSidedDeim_eq_deimProj_mul_transpose, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem twoSidedDeim_sub (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (X Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (X - Y) =
      twoSidedDeim Φ_l D_l Φ_r D_r X - twoSidedDeim Φ_l D_l Φ_r D_r Y := by
  simp [twoSidedDeim_eq_deimProj_mul_transpose, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =] theorem twoSidedDeim_smul (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (c : ℝ) (Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (c • Y) = c • twoSidedDeim Φ_l D_l Φ_r D_r Y := by
  simp [twoSidedDeim_eq_deimProj_mul_transpose]

/-- Transpose duality of `Matrix.twoSidedDeim`. -/
@[simp, grind =] theorem transpose_twoSidedDeim (Φ_l D_l : Matrix m p_l ℝ)
    (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) :
    (twoSidedDeim Φ_l D_l Φ_r D_r Y)ᵀ = twoSidedDeim Φ_r D_r Φ_l D_l Yᵀ := by
  rw [twoSidedDeim_eq_deimProj_mul_transpose, twoSidedDeim_eq_deimProj_mul_transpose]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- **Kronecker vectorization of `Matrix.twoSidedDeim`**. -/
theorem vec_twoSidedDeim (Φ_l D_l : Matrix m p_l ℝ) (Φ_r D_r : Matrix n p_r ℝ)
    (Y : Matrix m n ℝ) :
    (twoSidedDeim Φ_l D_l Φ_r D_r Y).vec = (deimProj Φ_r D_r ⊗ₖ deimProj Φ_l D_l) *ᵥ Y.vec := by
  rw [twoSidedDeim_eq_deimProj_mul_transpose, ← kronecker_mulVec_vec]

/-- **Idempotence of `Matrix.twoSidedDeim`** under `IsUnit (D_lᵀ * Φ_l)` and
`IsUnit (D_rᵀ * Φ_r)`. -/
theorem twoSidedDeim_idem {Φ_l D_l : Matrix m p_l ℝ} {Φ_r D_r : Matrix n p_r ℝ}
    (hInvl : IsUnit (D_lᵀ * Φ_l)) (hInvr : IsUnit (D_rᵀ * Φ_r)) (Y : Matrix m n ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (twoSidedDeim Φ_l D_l Φ_r D_r Y) =
      twoSidedDeim Φ_l D_l Φ_r D_r Y := by
  rw [twoSidedDeim_eq_deimProj_mul_transpose, twoSidedDeim_eq_deimProj_mul_transpose]
  calc deimProj Φ_l D_l * (deimProj Φ_l D_l * Y * (deimProj Φ_r D_r)ᵀ) * (deimProj Φ_r D_r)ᵀ
      = (deimProj Φ_l D_l * deimProj Φ_l D_l) * Y *
          (deimProj Φ_r D_r * deimProj Φ_r D_r)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = deimProj Φ_l D_l * Y * (deimProj Φ_r D_r)ᵀ := by
        rw [deimProj_mul_self hInvl, deimProj_mul_self hInvr]

/-- **Subspace exactness of `Matrix.twoSidedDeim`** on $\Phi_l M \Phi_r^{\mathsf{T}}$. -/
theorem twoSidedDeim_mul_transpose {Φ_l D_l : Matrix m p_l ℝ} {Φ_r D_r : Matrix n p_r ℝ}
    (hInvl : IsUnit (D_lᵀ * Φ_l)) (hInvr : IsUnit (D_rᵀ * Φ_r)) (M : Matrix p_l p_r ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (Φ_l * M * Φ_rᵀ) = Φ_l * M * Φ_rᵀ := by
  rw [twoSidedDeim_eq_deimProj_mul_transpose]
  calc deimProj Φ_l D_l * (Φ_l * M * Φ_rᵀ) * (deimProj Φ_r D_r)ᵀ
      = (deimProj Φ_l D_l * Φ_l) * M * (deimProj Φ_r D_r * Φ_r)ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Φ_l * M * Φ_rᵀ := by rw [deimProj_mul_left hInvl, deimProj_mul_left hInvr]

/-- Subspace exactness of `Matrix.twoSidedDeim` stated via `Matrix.twoSidedLift`. -/
theorem twoSidedDeim_twoSidedLift {Φ_l D_l : Matrix m p_l ℝ} {Φ_r D_r : Matrix n p_r ℝ}
    (hInvl : IsUnit (D_lᵀ * Φ_l)) (hInvr : IsUnit (D_rᵀ * Φ_r)) (M : Matrix p_l p_r ℝ) :
    twoSidedDeim Φ_l D_l Φ_r D_r (twoSidedLift Φ_l Φ_r M) = twoSidedLift Φ_l Φ_r M := by
  rw [twoSidedLift_def]; exact twoSidedDeim_mul_transpose hInvl hInvr M

/-- **Generalized submatrix interpolation**:
`D_lᵀ * twoSidedDeim Φ_l D_l Φ_r D_r Y * D_r = D_lᵀ * Y * D_r`. -/
theorem transpose_mul_twoSidedDeim_mul {Φ_l D_l : Matrix m p_l ℝ} {Φ_r D_r : Matrix n p_r ℝ}
    (hInvl : IsUnit (D_lᵀ * Φ_l)) (hInvr : IsUnit (D_rᵀ * Φ_r)) (Y : Matrix m n ℝ) :
    D_lᵀ * twoSidedDeim Φ_l D_l Φ_r D_r Y * D_r = D_lᵀ * Y * D_r := by
  have hPr : (deimProj Φ_r D_r)ᵀ * D_r = D_r := by
    simpa only [transpose_mul, transpose_transpose] using
      congrArg Matrix.transpose (transpose_mul_deimProj hInvr)
  rw [twoSidedDeim_eq_deimProj_mul_transpose]
  calc D_lᵀ * (deimProj Φ_l D_l * Y * (deimProj Φ_r D_r)ᵀ) * D_r
      = (D_lᵀ * deimProj Φ_l D_l) * Y * ((deimProj Φ_r D_r)ᵀ * D_r) := by
        simp only [Matrix.mul_assoc]
    _ = D_lᵀ * Y * D_r := by rw [transpose_mul_deimProj hInvl, hPr]

/-- Bilateral residual decomposition for `Matrix.twoSidedDeim` relative to `twoSidedLift Φ_l Φ_r M`.
-/
theorem sub_twoSidedDeim_eq_add [DecidableEq m] [DecidableEq n] {Φ_l D_l : Matrix m p_l ℝ}
    {Φ_r D_r : Matrix n p_r ℝ} (hInvl : IsUnit (D_lᵀ * Φ_l)) (hInvr : IsUnit (D_rᵀ * Φ_r))
    (Y : Matrix m n ℝ) (M : Matrix p_l p_r ℝ) :
    Y - twoSidedDeim Φ_l D_l Φ_r D_r Y =
      (1 - deimProj Φ_l D_l) * (Y - twoSidedLift Φ_l Φ_r M) +
        deimProj Φ_l D_l * (Y - twoSidedLift Φ_l Φ_r M) * (1 - deimProj Φ_r D_r)ᵀ := by
  have htel : ∀ W : Matrix m n ℝ, W - twoSidedDeim Φ_l D_l Φ_r D_r W =
      (1 - deimProj Φ_l D_l) * W + deimProj Φ_l D_l * W * (1 - deimProj Φ_r D_r)ᵀ := fun W ↦ by
    rw [twoSidedDeim_eq_deimProj_mul_transpose, transpose_sub, transpose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [← htel (Y - twoSidedLift Φ_l Φ_r M), twoSidedDeim_sub, twoSidedDeim_twoSidedLift hInvl hInvr]
  abel

/-- **Projected Two-Sided POD-DEIM operator (`2S-POD-DEIM`)**. -/
noncomputable def twoSidedPodDeim (U_l : Matrix m k_l ℝ) (Φ_l D_l : Matrix m p_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) : Matrix k_l k_r ℝ :=
  twoSidedProj U_l U_r (twoSidedDeim Φ_l D_l Φ_r D_r Y)

/-- Unfolded definition of `Matrix.twoSidedPodDeim`. -/
theorem twoSidedPodDeim_def (U_l : Matrix m k_l ℝ) (Φ_l D_l : Matrix m p_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) :
    twoSidedPodDeim U_l Φ_l D_l U_r Φ_r D_r Y =
      twoSidedProj U_l U_r (twoSidedDeim Φ_l D_l Φ_r D_r Y) := by rfl

/-- **Offline-online factored formula for `Matrix.twoSidedPodDeim`**. -/
theorem twoSidedPodDeim_eq_offline_mul (U_l : Matrix m k_l ℝ) (Φ_l D_l : Matrix m p_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) :
    twoSidedPodDeim U_l Φ_l D_l U_r Φ_r D_r Y =
      (U_lᵀ * Φ_l * (D_lᵀ * Φ_l)⁻¹) * (D_lᵀ * Y * D_r) * ((Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ * U_r) := by
  simp only [twoSidedPodDeim_def, twoSidedProj_def, twoSidedDeim_def, Matrix.mul_assoc]

/-- `Matrix.twoSidedPodDeim` expressed symmetrically via `Matrix.twoSidedLift`. -/
theorem twoSidedPodDeim_eq_twoSidedLift (U_l : Matrix m k_l ℝ) (Φ_l D_l : Matrix m p_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r D_r : Matrix n p_r ℝ) (Y : Matrix m n ℝ) :
    twoSidedPodDeim U_l Φ_l D_l U_r Φ_r D_r Y =
      twoSidedLift (U_lᵀ * Φ_l * (D_lᵀ * Φ_l)⁻¹) (U_rᵀ * Φ_r * (D_rᵀ * Φ_r)⁻¹)
        (D_lᵀ * Y * D_r) := by
  have hWr : (U_rᵀ * Φ_r * (D_rᵀ * Φ_r)⁻¹)ᵀ = (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ * U_r := by
    calc (U_rᵀ * Φ_r * (D_rᵀ * Φ_r)⁻¹)ᵀ
        = ((D_rᵀ * Φ_r)ᵀ)⁻¹ * Φ_rᵀ * U_r := by
          simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
      _ = (Φ_rᵀ * D_r)⁻¹ * Φ_rᵀ * U_r := by rw [transpose_mul, transpose_transpose]
  rw [twoSidedLift_def, hWr, ← twoSidedPodDeim_eq_offline_mul]
end TwoSidedDeim

/-! ### 3. Elementwise, Hadamard, and Stencil-Selection Low-Dimensional Compression -/

section HadamardAndStencilCompression
variable {m n e k_l k_r r_l r_r σ : Type*}

/-- Right-multiplying by `Matrix.deimSelectionMatrix p_r` extracts the columns indexed by `p_r`. -/
theorem mul_deimSelectionMatrix [Fintype n] [DecidableEq n] (Y : Matrix m n ℝ) (p_r : r_r → n) :
    Y * deimSelectionMatrix p_r = Y.submatrix id p_r := by
  ext i j; simp [Matrix.mul_apply, deimSelectionMatrix_apply]

/-- Left selection commutes with every entrywise function `φ : ℝ → ℝ`. -/
theorem transpose_deimSelectionMatrix_mul_map [Fintype m] [DecidableEq m] (p_l : r_l → m)
    (Y : Matrix m n ℝ) (φ : ℝ → ℝ) :
    (deimSelectionMatrix p_l)ᵀ * Y.map φ = ((deimSelectionMatrix p_l)ᵀ * Y).map φ := by
  rw [transpose_deimSelectionMatrix_mul, transpose_deimSelectionMatrix_mul]; rfl

/-- Right selection commutes with every entrywise function `φ : ℝ → ℝ`. -/
theorem map_mul_deimSelectionMatrix [Fintype n] [DecidableEq n] (Y : Matrix m n ℝ)
    (p_r : r_r → n) (φ : ℝ → ℝ) :
    Y.map φ * deimSelectionMatrix p_r = (Y * deimSelectionMatrix p_r).map φ := by
  rw [mul_deimSelectionMatrix, mul_deimSelectionMatrix]; rfl

/-- **Right Hadamard-selection distributivity**. -/
theorem hadamard_mul_deimSelectionMatrix [Fintype n] [DecidableEq n] (X Y : Matrix m n ℝ)
    (p_r : r_r → n) :
    (X ⊙ Y) * deimSelectionMatrix p_r =
      (X * deimSelectionMatrix p_r) ⊙ (Y * deimSelectionMatrix p_r) := by
  rw [mul_deimSelectionMatrix, mul_deimSelectionMatrix, mul_deimSelectionMatrix, submatrix_hadamard]

/-- **Left Hadamard-selection distributivity**. -/
theorem transpose_deimSelectionMatrix_mul_hadamard [Fintype m] [DecidableEq m] (p_l : r_l → m)
    (X Y : Matrix m n ℝ) :
    (deimSelectionMatrix p_l)ᵀ * (X ⊙ Y) =
      ((deimSelectionMatrix p_l)ᵀ * X) ⊙ ((deimSelectionMatrix p_l)ᵀ * Y) := by
  rw [transpose_deimSelectionMatrix_mul, transpose_deimSelectionMatrix_mul,
    transpose_deimSelectionMatrix_mul, submatrix_hadamard]

section TwoSidedSelection
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Two-sided selection extraction**: `(deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r =
Y.submatrix p_l p_r`. -/
theorem transpose_deimSelectionMatrix_mul_deimSelectionMatrix (p_l : r_l → m) (p_r : r_r → n)
    (Y : Matrix m n ℝ) :
    (deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r = Y.submatrix p_l p_r := by
  rw [transpose_deimSelectionMatrix_mul, mul_deimSelectionMatrix]; rfl

/-- Entrywise interpolation of `Matrix.twoSidedDeim` at all selected index pairs `(p_l i, p_r j)`.
-/
theorem twoSidedDeim_selection_interp_apply [Fintype r_l] [Fintype r_r]
    [DecidableEq r_l] [DecidableEq r_r] {Φ_l : Matrix m r_l ℝ} {Φ_r : Matrix n r_r ℝ}
    {p_l : r_l → m} {p_r : r_r → n} (hInvl : IsUnit ((deimSelectionMatrix p_l)ᵀ * Φ_l))
    (hInvr : IsUnit ((deimSelectionMatrix p_r)ᵀ * Φ_r)) (Y : Matrix m n ℝ) (i : r_l) (j : r_r) :
    twoSidedDeim Φ_l (deimSelectionMatrix p_l) Φ_r (deimSelectionMatrix p_r) Y (p_l i) (p_r j) =
      Y (p_l i) (p_r j) := by
  have hsub := transpose_mul_twoSidedDeim_mul hInvl hInvr Y
  rw [transpose_deimSelectionMatrix_mul_deimSelectionMatrix,
    transpose_deimSelectionMatrix_mul_deimSelectionMatrix] at hsub
  exact congrFun (congrFun hsub i) j

/-- Compressed submatrix evaluation of `twoSidedLift U_l U_r X_hat`. -/
theorem transpose_deimSelectionMatrix_mul_twoSidedLift_mul [Fintype k_l] [Fintype k_r]
    (p_l : r_l → m) (p_r : r_r → n) (U_l : Matrix m k_l ℝ) (U_r : Matrix n k_r ℝ)
    (X_hat : Matrix k_l k_r ℝ) :
    (deimSelectionMatrix p_l)ᵀ * twoSidedLift U_l U_r X_hat * deimSelectionMatrix p_r =
      ((deimSelectionMatrix p_l)ᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r) := by
  simp only [twoSidedLift_def, Matrix.mul_assoc]

/-- **Two-sided elementwise map compression** for any `φ : ℝ → ℝ`. -/
theorem transpose_deimSelectionMatrix_mul_map_mul (p_l : r_l → m) (p_r : r_r → n)
    (Y : Matrix m n ℝ) (φ : ℝ → ℝ) :
    (deimSelectionMatrix p_l)ᵀ * Y.map φ * deimSelectionMatrix p_r =
      ((deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r).map φ := by
  rw [transpose_deimSelectionMatrix_mul_map, map_mul_deimSelectionMatrix]

/-- Two-sided elementwise `abs` compression for `Matrix.deimSelectionMatrix`. -/
theorem transpose_deimSelectionMatrix_mul_map_abs_mul (p_l : r_l → m) (p_r : r_r → n)
    (Y : Matrix m n ℝ) :
    (deimSelectionMatrix p_l)ᵀ * Y.map abs * deimSelectionMatrix p_r =
      ((deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r).map abs :=
  transpose_deimSelectionMatrix_mul_map_mul p_l p_r Y abs

/-- Two-sided elementwise square `fun x ↦ x ^ 2` compression for `Matrix.deimSelectionMatrix`. -/
theorem transpose_deimSelectionMatrix_mul_map_sq_mul (p_l : r_l → m) (p_r : r_r → n)
    (Y : Matrix m n ℝ) :
    (deimSelectionMatrix p_l)ᵀ * Y.map (fun x ↦ x ^ 2) * deimSelectionMatrix p_r =
      ((deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r).map (fun x ↦ x ^ 2) :=
  transpose_deimSelectionMatrix_mul_map_mul p_l p_r Y (fun x ↦ x ^ 2)

/-- **Two-sided Hadamard-selection distributivity**. -/
theorem transpose_deimSelectionMatrix_mul_hadamard_mul (p_l : r_l → m) (p_r : r_r → n)
    (X Y : Matrix m n ℝ) :
    (deimSelectionMatrix p_l)ᵀ * (X ⊙ Y) * deimSelectionMatrix p_r =
      ((deimSelectionMatrix p_l)ᵀ * X * deimSelectionMatrix p_r) ⊙
        ((deimSelectionMatrix p_l)ᵀ * Y * deimSelectionMatrix p_r) := by
  rw [transpose_deimSelectionMatrix_mul_hadamard, hadamard_mul_deimSelectionMatrix]
end TwoSidedSelection

/-- Compressed submatrix evaluation of `Cᵀ * twoSidedLift U_l U_r X_hat`. -/
theorem transpose_deimSelectionMatrix_mul_transpose_mul_twoSidedLift [Fintype m] [Fintype n]
    [Fintype e] [Fintype k_l] [Fintype k_r] [DecidableEq n] [DecidableEq e]
    (q : r_l → e) (p_r : r_r → n) (C : Matrix m e ℝ) (U_l : Matrix m k_l ℝ)
    (U_r : Matrix n k_r ℝ) (X_hat : Matrix k_l k_r ℝ) :
    (deimSelectionMatrix q)ᵀ * (Cᵀ * twoSidedLift U_l U_r X_hat) * deimSelectionMatrix p_r =
      ((deimSelectionMatrix q)ᵀ * Cᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r) := by
  simp only [twoSidedLift_def, Matrix.mul_assoc]

private lemma finset_sum_mul_matrix {a b d : Type*} [Fintype b] (s : Finset σ)
    (F : σ → Matrix a b ℝ) (G : Matrix b d ℝ) :
    (∑ x ∈ s, F x) * G = ∑ x ∈ s, F x * G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Matrix.add_mul, ih, Finset.sum_insert hx]

/-- **Sparse multi-point stencil Hadamard compression** for
`L_mat = ∑ s : σ, c s • (deimSelectionMatrix (q s))ᵀ`. -/
theorem stencil_sum_mul_hadamard_mul_deimSelectionMatrix [Fintype e] [Fintype n] [Fintype σ]
    [DecidableEq e] [DecidableEq n] {L_mat : Matrix r_l e ℝ} {c : σ → ℝ} {q : σ → r_l → e}
    (hL : L_mat = ∑ s : σ, c s • (deimSelectionMatrix (q s))ᵀ)
    (X Y : Matrix e n ℝ) (p_r : r_r → n) :
    L_mat * (X ⊙ Y) * deimSelectionMatrix p_r =
      ∑ s : σ, c s • (((deimSelectionMatrix (q s))ᵀ * X * deimSelectionMatrix p_r) ⊙
        ((deimSelectionMatrix (q s))ᵀ * Y * deimSelectionMatrix p_r)) := by
  rw [hL, finset_sum_mul_matrix, finset_sum_mul_matrix]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, transpose_deimSelectionMatrix_mul_hadamard_mul]

section TwoPointStencil
variable [Fintype m] [Fintype n] [Fintype e] [Fintype k_l] [Fintype k_r]
  [DecidableEq m] [DecidableEq n] [DecidableEq e]

/-- **Two-point finite-difference stencil Hadamard compression for quadratic fluxes**. -/
theorem twoPointStencil_hadamard_sq_twoSidedLift {p_l : r_l → m} {p_plus p_zero : r_l → e}
    (p_r : r_r → n) {B : Matrix e m ℝ} (C : Matrix m e ℝ) {h : ℝ}
    (hB : (deimSelectionMatrix p_l)ᵀ * Bᵀ =
      h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ))
    (U_l : Matrix m k_l ℝ) (U_r : Matrix n k_r ℝ) (X_hat : Matrix k_l k_r ℝ) :
    (deimSelectionMatrix p_l)ᵀ *
        (Bᵀ * ((Cᵀ * twoSidedLift U_l U_r X_hat) ⊙ (Cᵀ * twoSidedLift U_l U_r X_hat))) *
        deimSelectionMatrix p_r =
      h⁻¹ • (((((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat *
            (U_rᵀ * deimSelectionMatrix p_r)) ⊙
          (((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r))) -
        ((((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r)) ⊙
          (((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat *
            (U_rᵀ * deimSelectionMatrix p_r)))) := by
  let Z : Matrix e n ℝ := Cᵀ * twoSidedLift U_l U_r X_hat
  calc (deimSelectionMatrix p_l)ᵀ * (Bᵀ * (Z ⊙ Z)) * deimSelectionMatrix p_r
      = ((deimSelectionMatrix p_l)ᵀ * Bᵀ) * (Z ⊙ Z) * deimSelectionMatrix p_r := by
        simp only [Matrix.mul_assoc]
    _ = h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ * (Z ⊙ Z) * deimSelectionMatrix p_r -
          (deimSelectionMatrix p_zero)ᵀ * (Z ⊙ Z) * deimSelectionMatrix p_r) := by
        rw [hB, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul]
    _ = _ := by
        rw [transpose_deimSelectionMatrix_mul_hadamard_mul,
          transpose_deimSelectionMatrix_mul_hadamard_mul]
        simp only [Z, transpose_deimSelectionMatrix_mul_transpose_mul_twoSidedLift]

/-- **Two-point finite-difference stencil Hadamard compression for absolute-value fluxes**. -/
theorem twoPointStencil_map_abs_hadamard_twoSidedLift {p_l : r_l → m} {p_plus p_zero : r_l → e}
    (p_r : r_r → n) {B : Matrix e m ℝ} (C G : Matrix m e ℝ) {h : ℝ}
    (hB : (deimSelectionMatrix p_l)ᵀ * Bᵀ =
      h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ))
    (U_l : Matrix m k_l ℝ) (U_r : Matrix n k_r ℝ) (X_hat : Matrix k_l k_r ℝ) :
    (deimSelectionMatrix p_l)ᵀ *
        (Bᵀ * (((Cᵀ * twoSidedLift U_l U_r X_hat).map abs) ⊙ (Gᵀ * twoSidedLift U_l U_r X_hat))) *
        deimSelectionMatrix p_r =
      h⁻¹ • ((((((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat *
            (U_rᵀ * deimSelectionMatrix p_r)).map abs) ⊙
          (((deimSelectionMatrix p_plus)ᵀ * Gᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r))) -
        (((((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat *
            (U_rᵀ * deimSelectionMatrix p_r)).map abs) ⊙
          (((deimSelectionMatrix p_zero)ᵀ * Gᵀ * U_l) * X_hat *
            (U_rᵀ * deimSelectionMatrix p_r)))) := by
  let Z : Matrix e n ℝ := Cᵀ * twoSidedLift U_l U_r X_hat
  let W : Matrix e n ℝ := Gᵀ * twoSidedLift U_l U_r X_hat
  calc (deimSelectionMatrix p_l)ᵀ * (Bᵀ * (Z.map abs ⊙ W)) * deimSelectionMatrix p_r
      = ((deimSelectionMatrix p_l)ᵀ * Bᵀ) * (Z.map abs ⊙ W) * deimSelectionMatrix p_r := by
        simp only [Matrix.mul_assoc]
    _ = h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ * (Z.map abs ⊙ W) * deimSelectionMatrix p_r -
          (deimSelectionMatrix p_zero)ᵀ * (Z.map abs ⊙ W) * deimSelectionMatrix p_r) := by
        rw [hB, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul]
    _ = _ := by
        rw [transpose_deimSelectionMatrix_mul_hadamard_mul,
          transpose_deimSelectionMatrix_mul_hadamard_mul,
          transpose_deimSelectionMatrix_mul_map_abs_mul,
          transpose_deimSelectionMatrix_mul_map_abs_mul]
        simp only [Z, W, transpose_deimSelectionMatrix_mul_transpose_mul_twoSidedLift]

/-- **Online-compressed 2S-POD-DEIM quadratic stencil formula** in `Matrix k_l k_r ℝ`. -/
theorem twoSidedPodDeim_twoPointStencil_hadamard_sq [Fintype r_l] [Fintype r_r]
    [DecidableEq r_l] [DecidableEq r_r] {p_l : r_l → m} {p_plus p_zero : r_l → e}
    (p_r : r_r → n) {B : Matrix e m ℝ} (C : Matrix m e ℝ) {h : ℝ}
    (hB : (deimSelectionMatrix p_l)ᵀ * Bᵀ =
      h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ))
    (U_l : Matrix m k_l ℝ) (Φ_l : Matrix m r_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r : Matrix n r_r ℝ) (X_hat : Matrix k_l k_r ℝ) :
    twoSidedPodDeim U_l Φ_l (deimSelectionMatrix p_l) U_r Φ_r (deimSelectionMatrix p_r)
        (Bᵀ * ((Cᵀ * twoSidedLift U_l U_r X_hat) ⊙ (Cᵀ * twoSidedLift U_l U_r X_hat))) =
      h⁻¹ • twoSidedLift (U_lᵀ * Φ_l * ((deimSelectionMatrix p_l)ᵀ * Φ_l)⁻¹)
        (U_rᵀ * Φ_r * ((deimSelectionMatrix p_r)ᵀ * Φ_r)⁻¹)
        (((((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat * (U_rᵀ * deimSelectionMatrix p_r)) ⊙
            (((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r))) -
          ((((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r)) ⊙
            (((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r)))) := by
  rw [twoSidedPodDeim_eq_twoSidedLift,
    twoPointStencil_hadamard_sq_twoSidedLift p_r C hB U_l U_r X_hat, twoSidedLift_smul]

/-- **Online-compressed 2S-POD-DEIM absolute-value stencil formula** in `Matrix k_l k_r ℝ`. -/
theorem twoSidedPodDeim_twoPointStencil_map_abs_hadamard [Fintype r_l] [Fintype r_r]
    [DecidableEq r_l] [DecidableEq r_r] {p_l : r_l → m} {p_plus p_zero : r_l → e}
    (p_r : r_r → n) {B : Matrix e m ℝ} (C G : Matrix m e ℝ) {h : ℝ}
    (hB : (deimSelectionMatrix p_l)ᵀ * Bᵀ =
      h⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ))
    (U_l : Matrix m k_l ℝ) (Φ_l : Matrix m r_l ℝ)
    (U_r : Matrix n k_r ℝ) (Φ_r : Matrix n r_r ℝ) (X_hat : Matrix k_l k_r ℝ) :
    twoSidedPodDeim U_l Φ_l (deimSelectionMatrix p_l) U_r Φ_r (deimSelectionMatrix p_r)
        (Bᵀ * (((Cᵀ * twoSidedLift U_l U_r X_hat).map abs) ⊙ (Gᵀ * twoSidedLift U_l U_r X_hat))) =
      h⁻¹ • twoSidedLift (U_lᵀ * Φ_l * ((deimSelectionMatrix p_l)ᵀ * Φ_l)⁻¹)
        (U_rᵀ * Φ_r * ((deimSelectionMatrix p_r)ᵀ * Φ_r)⁻¹)
        ((((((deimSelectionMatrix p_plus)ᵀ * Cᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r)).map abs) ⊙
            (((deimSelectionMatrix p_plus)ᵀ * Gᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r))) -
          (((((deimSelectionMatrix p_zero)ᵀ * Cᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r)).map abs) ⊙
            (((deimSelectionMatrix p_zero)ᵀ * Gᵀ * U_l) * X_hat *
              (U_rᵀ * deimSelectionMatrix p_r)))) := by
  rw [twoSidedPodDeim_eq_twoSidedLift,
    twoPointStencil_map_abs_hadamard_twoSidedLift p_r C G hB U_l U_r X_hat, twoSidedLift_smul]
end TwoPointStencil
end HadamardAndStencilCompression

/-! ### 4. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-square rank-one witness on `Matrix (Fin 3) (Fin 3) ℝ`**: verifies exactness of
`twoSidedProj` and `twoSidedDeim` on `X_hat : Matrix (Fin 2) (Fin 1) ℝ`, a strictly positive
Pythagorean error decomposition `4 + 125 = 129`, and exact two-point finite-difference Hadamard
stencil compression producing `(96, -128)ᵀ`. -/
theorem twoSidedDeim_witness_fin_three :
    let U_l : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let U_r : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5], ![0]]
    let X_hat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![5], ![10]]
    let L : Matrix (Fin 3) (Fin 3) ℝ := twoSidedLift U_l U_r X_hat
    let X : Matrix (Fin 3) (Fin 3) ℝ := L + Matrix.single 2 2 2
    let p_l : Fin 2 → Fin 3 := ![0, 1]; let p_plus : Fin 2 → Fin 3 := ![1, 2]
    let p_zero : Fin 2 → Fin 3 := ![0, 1]; let p_r : Fin 1 → Fin 3 := ![1]
    let D_l : Matrix (Fin 3) (Fin 2) ℝ := deimSelectionMatrix p_l
    let D_r : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix p_r
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, 0, 0], ![2, -2, 0], ![0, 2, 0]]
    U_lᵀ * U_l = 1 ∧ U_rᵀ * U_r = 1 ∧ L ≠ 0 ∧ twoSidedProj U_l U_r L = X_hat ∧
      IsUnit (D_lᵀ * U_l) ∧ IsUnit (D_rᵀ * U_r) ∧ twoSidedDeim U_l D_l U_r D_r L = L ∧
      X - twoSidedOrthProj U_l U_r X ≠ 0 ∧
      ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace = 4 ∧
      ((twoSidedProj U_l U_r X)ᵀ * twoSidedProj U_l U_r X).trace = 125 ∧
      (Xᵀ * X).trace = 129 ∧
      D_lᵀ * Bᵀ = (1 / 2 : ℝ)⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ) ∧
      D_lᵀ * (Bᵀ * (L ⊙ L)) * D_r = Matrix.of ![![96], ![-128]] := by
  intro U_l U_r X_hat L X p_l p_plus p_zero p_r D_l D_r B
  have hUl : U_lᵀ * U_l = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_l, Matrix.mul_apply, Fin.sum_univ_three]
  have hUr : U_rᵀ * U_r = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U_r, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hL_eq : L = Matrix.of ![![3, 4, 0], ![6, 8, 0], ![0, 0, 0]] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, U_l, U_r, X_hat, Fin.sum_univ_two]) <;> norm_num
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [hL_eq] at h00; norm_num at h00
  have hDlUl : D_lᵀ * U_l = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D_l, p_l, U_l, transpose_deimSelectionMatrix_mul]
  have hInvl : IsUnit (D_lᵀ * U_l) := hDlUl ▸ isUnit_one
  have hDrUr : D_rᵀ * U_r = Matrix.of ![![4 / 5]] := by
    ext i j; fin_cases i; fin_cases j; simp [D_r, p_r, U_r, transpose_deimSelectionMatrix_mul]
  have hInvr : IsUnit (D_rᵀ * U_r) := by
    rw [Matrix.isUnit_iff_isUnit_det, hDrUr, det_unique]; norm_num
  have hPX : twoSidedProj U_l U_r X = X_hat := by
    have hP2 : twoSidedProj U_l U_r (Matrix.single (2 : Fin 3) 2 (2 : ℝ)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U_l, U_r, Fin.sum_univ_three]
    rw [twoSidedProj_add, twoSidedProj_twoSidedLift hUl hUr, hP2, add_zero]
  have hRes : X - twoSidedOrthProj U_l U_r X = Matrix.single 2 2 2 := by
    rw [twoSidedOrthProj_eq_twoSidedLift_twoSidedProj, hPX]
    change L + Matrix.single 2 2 2 - L = Matrix.single 2 2 2; abel
  have hRes_ne : X - twoSidedOrthProj U_l U_r X ≠ 0 := fun h0 ↦ by
    rw [hRes] at h0; have h22 := congrFun (congrFun h0 2) 2; simp at h22
  have htrRes :
      ((X - twoSidedOrthProj U_l U_r X)ᵀ * (X - twoSidedOrthProj U_l U_r X)).trace = 4 := by
    rw [hRes]; simp [Matrix.trace]; norm_num
  have htrProj : ((twoSidedProj U_l U_r X)ᵀ * twoSidedProj U_l U_r X).trace = 125 := by
    rw [hPX]; simp [X_hat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htrX : (Xᵀ * X).trace = 129 := by
    rw [← trace_sub_twoSidedOrthProj_add_trace_twoSidedProj hUl hUr X, htrRes, htrProj]; norm_num
  have hB_stencil : D_lᵀ * Bᵀ =
      (1 / 2 : ℝ)⁻¹ • ((deimSelectionMatrix p_plus)ᵀ - (deimSelectionMatrix p_zero)ᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D_l, B, p_l, p_plus, p_zero, transpose_deimSelectionMatrix_mul,
        deimSelectionMatrix_apply]
  have hCp : ((deimSelectionMatrix p_plus)ᵀ * U_l) * X_hat * (U_rᵀ * D_r) =
      Matrix.of ![![8], ![0]] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_l, U_r, X_hat, D_r, p_plus, p_r, deimSelectionMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]); norm_num
  have hCz : ((deimSelectionMatrix p_zero)ᵀ * U_l) * X_hat * (U_rᵀ * D_r) =
      Matrix.of ![![4], ![8]] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_l, U_r, X_hat, D_r, p_zero, p_r, deimSelectionMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]) <;> norm_num
  have hStencilEval : D_lᵀ * (Bᵀ * (L ⊙ L)) * D_r = Matrix.of ![![96], ![-128]] := by
    have hcomp := twoPointStencil_hadamard_sq_twoSidedLift p_r (1 : Matrix (Fin 3) (Fin 3) ℝ)
      hB_stencil U_l U_r X_hat
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at hcomp
    change D_lᵀ * (Bᵀ * (L ⊙ L)) * D_r = _ at hcomp
    rw [hcomp, hCp, hCz]; (ext i j; fin_cases i <;> fin_cases j <;> simp) <;> norm_num
  exact ⟨hUl, hUr, hL_ne, twoSidedProj_twoSidedLift hUl hUr X_hat, hInvl, hInvr,
    twoSidedDeim_twoSidedLift hInvl hInvr X_hat, hRes_ne, htrRes, htrProj, htrX,
    hB_stencil, hStencilEval⟩

/-- **Negative sharpness witness for mismatched two-sided Galerkin projection**: for orthonormal
bases `U_l ≠ U_r` in `Matrix (Fin 3) (Fin 2) ℝ` and positive definite diagonal `A₁, A₂`, replacing
`U_lᵀ * A₁ * U_l` by `U_lᵀ * A₁ * U_r` both falsifies the Sylvester Galerkin identity and fails to
preserve accretivity. -/
theorem twoSidedGalerkin_mismatched_witness_fin_three :
    let U_l : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let U_r : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 3, 5]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 4, 6]
    let X_hat : Matrix (Fin 2) (Fin 2) ℝ := 1
    U_lᵀ * U_l = 1 ∧ U_rᵀ * U_r = 1 ∧ U_l ≠ U_r ∧ A₁.PosDef ∧ A₂.PosDef ∧
      (U_lᵀ * A₁ * U_l).PosDef ∧
      twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat + twoSidedLift U_l U_r X_hat * A₂) ≠
        (U_lᵀ * A₁ * U_r) * X_hat + X_hat * (U_rᵀ * A₂ * U_r) ∧
      ¬ (U_lᵀ * A₁ * U_r).IsAccretive := by
  intro U_l U_r A₁ A₂ X_hat
  have hUl : U_lᵀ * U_l = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_l, Matrix.mul_apply, Fin.sum_univ_three]
  have hUr : U_rᵀ * U_r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_r, Matrix.mul_apply, Fin.sum_univ_three]
  have hne : U_l ≠ U_r := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0; simp [U_l, U_r] at h00
  have hA₁ : A₁.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hA₂ : A₂.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hGal_ne :
      twoSidedProj U_l U_r (A₁ * twoSidedLift U_l U_r X_hat + twoSidedLift U_l U_r X_hat * A₂) ≠
        (U_lᵀ * A₁ * U_r) * X_hat + X_hat * (U_rᵀ * A₂ * U_r) := by
    rw [twoSidedProj_sylvester_add hUl hUr]; intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [U_l, U_r, A₁, A₂, X_hat, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hnotAcc : ¬ (U_lᵀ * A₁ * U_r).IsAccretive := by
    rw [isAccretive_real_iff_dotProduct]; push Not; refine ⟨![1, -1], ?_⟩
    simp [U_l, U_r, A₁, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  exact ⟨hUl, hUr, hne, hA₁, hA₂, hA₁.transpose_mul_mul_same_of_transpose_mul_self hUl,
    hGal_ne, hnotAcc⟩

end Witnesses

end Matrix
