module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Calculus.Gradient

/-!
# Kronecker Partial-Trace Contractions, Frobenius Projections, and Gradient Chain Rules

Left and right Kronecker partial-trace contractions on rectangular matrices, Frobenius adjointness
and norm multiplicativity, factorized block-slice formulas (`B = B_L * B_R`, `A = A_L * A_R`),
orthogonal least-squares projections onto Kronecker subspaces, continuous linear maps, and
unconditional Fréchet-derivative and gradient chain rules over `ℝ` and `ℂ` (`[RCLike 𝕜]`).

Because adjointness avoids dividing by `‖B‖ ^ 2` or `‖A‖ ^ 2`, the gradient chain rules hold
unconditionally, including when `B = 0` or `A = 0`. For `B ≠ 0` (resp. `A ≠ 0`), rescaling gives
the unique Frobenius orthogonal projection `Matrix.kroneckerLeftProj` (resp. `kroneckerRightProj`).

## Main declarations

* Contractions: `Matrix.kroneckerLeftContract`, `Matrix.kroneckerRightContract` (with `_def`,
  `@[simp, grind =]` apply, swap-duality, linearity, conjugate-linearity, transpose,
  conjugate-transpose, star-homomorphism, `Complex.ofReal`, partial-trace, and Kronecker APIs).
* Frobenius adjointness & norms: `Matrix.frobenius_inner_kronecker_left`,
  `Matrix.frobenius_inner_kronecker_right`, `Matrix.re_frobenius_inner_kronecker_left`,
  `Matrix.re_frobenius_inner_kronecker_right`, `Matrix.frobenius_inner_kronecker_kronecker`,
  `Matrix.frobenius_norm_sq_kronecker`, `Matrix.frobenius_norm_kronecker`,
  `Matrix.frobenius_norm_kroneckerLeftContract_le`,
  `Matrix.frobenius_norm_kroneckerRightContract_le`.
* Factorized block-slice formulas: `Matrix.kroneckerLeftContract_mul_apply`,
  `Matrix.kroneckerRightContract_mul_apply`, `Matrix.kroneckerLeftContract_mul_eq_sum_slice`,
  `Matrix.kroneckerRightContract_mul_eq_sum_slice`,
  `Matrix.kroneckerLeftContract_mul_eq_sum_single_slice`,
  `Matrix.kroneckerRightContract_mul_eq_sum_single_slice`,
  `Matrix.map_ofReal_kroneckerLeftContract_of_eq_mul`,
  `Matrix.map_ofReal_kroneckerRightContract_of_eq_mul`.
* Orthogonal projections: `Matrix.kroneckerLeftProj`, `Matrix.kroneckerRightProj` (unconditional
  scaling, orthogonality, Pythagorean decomposition, and least-squares uniqueness).
* Continuous linear maps & gradient bridge: `Matrix.kroneckerLeftCLM`, `Matrix.kroneckerRightCLM`,
  `Matrix.kroneckerLeftContractCLM`, `Matrix.kroneckerRightContractCLM`, `Matrix.frobeniusInnerCLM`,
  `Matrix.frobeniusReInnerCLM`, `Matrix.hasGradientAt_of_differentiableAt`.
* Gradient & real Fréchet chain rules: `Matrix.hasGradientAt_comp_kronecker_left`,
  `Matrix.hasGradientAt_comp_kronecker_right`, `Matrix.differentiableAt_comp_kronecker_left`,
  `Matrix.differentiableAt_comp_kronecker_right`, `Matrix.gradient_comp_kronecker_left`,
  `Matrix.gradient_comp_kronecker_right`, `Matrix.gradient_comp_kronecker_left_eq_smul_proj`,
  `Matrix.gradient_comp_kronecker_right_eq_smul_proj`,
  `Matrix.gradient_comp_kronecker_left_eq_sum_slice`,
  `Matrix.gradient_comp_kronecker_right_eq_sum_slice`,
  `Matrix.map_ofReal_gradient_comp_kronecker_left_eq_sum_slice`,
  `Matrix.map_ofReal_gradient_comp_kronecker_right_eq_sum_slice`,
  `Matrix.hasFDerivAt_re_inner_comp_kronecker_left`,
  `Matrix.hasFDerivAt_re_inner_comp_kronecker_right`.
* Concrete `Fin 2` witnesses: `Matrix.kroneckerLeftProj_fin_two_witness`,
  `Matrix.gradient_comp_kronecker_fin_two_witness`,
  `Matrix.kroneckerLeftContract_complex_factor_fin_two_witness`,
  `Matrix.gradient_comp_kronecker_zero_fin_two_witness`,
  `Matrix.not_unique_lsq_minimizer_zero_fin_two_witness`.
-/

public section

namespace Matrix

open scoped Kronecker ComplexConjugate InnerProductSpace

/-! ### 1. Left and right Kronecker partial-trace contractions -/

section ContractDef
variable {R n₁ n₂ m₁ m₂ : Type*} [NonUnitalNonAssocSemiring R] [Star R]

/-- Left Kronecker contraction of `Y` against `B`:
`(kroneckerLeftContract B Y) i j = ∑ k, ∑ l, star (B k l) * Y (i, k) (j, l)`. -/
def kroneckerLeftContract [Fintype m₁] [Fintype m₂]
    (B : Matrix m₁ m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) : Matrix n₁ n₂ R :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, star (B k l) * Y (i, k) (j, l)

/-- Right Kronecker contraction of `Y` against `A`:
`(kroneckerRightContract A Y) k l = ∑ i, ∑ j, star (A i j) * Y (i, k) (j, l)`. -/
def kroneckerRightContract [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) : Matrix m₁ m₂ R :=
  Matrix.of fun k l ↦ ∑ i, ∑ j, star (A i j) * Y (i, k) (j, l)

section LeftBasic
variable [Fintype m₁] [Fintype m₂]

/-- Definitional expansion of `Matrix.kroneckerLeftContract`. -/
theorem kroneckerLeftContract_def (B : Matrix m₁ m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B Y = Matrix.of fun i j ↦ ∑ k, ∑ l, star (B k l) * Y (i, k) (j, l) := by
  rfl

@[simp, grind =] theorem kroneckerLeftContract_apply (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    kroneckerLeftContract B Y i j = ∑ k, ∑ l, star (B k l) * Y (i, k) (j, l) := by rfl

/-- Left contraction equals right contraction after swapping product indices. -/
theorem kroneckerLeftContract_eq_rightContract_submatrix_swap (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B Y = kroneckerRightContract B (Y.submatrix Prod.swap Prod.swap) := by rfl

@[simp, grind =] theorem transpose_kroneckerLeftContract (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerLeftContract B Y)ᵀ = kroneckerLeftContract Bᵀ Yᵀ := by ext j i; exact Finset.sum_comm

@[simp, grind =] theorem kroneckerLeftContract_zero_right (B : Matrix m₁ m₂ R) :
    kroneckerLeftContract B (0 : Matrix (n₁ × m₁) (n₂ × m₂) R) = 0 := by ext i j; simp

@[simp, grind =] theorem kroneckerLeftContract_add_right (B : Matrix m₁ m₂ R)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B (Y₁ + Y₂) =
      kroneckerLeftContract B Y₁ + kroneckerLeftContract B Y₂ := by
  ext i j; simp [mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem kroneckerLeftContract_smul_right {S : Type*} [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] (c : S) (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B (c • Y) = c • kroneckerLeftContract B Y := by
  ext i j; simp [Finset.smul_sum, mul_smul_comm]

@[simp, grind =] theorem kroneckerLeftContract_smul_left {S : Type*} [Star S] [Monoid S]
    [DistribMulAction S R] [StarModule S R] [IsScalarTower S R R] (c : S) (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (c • B) Y = star c • kroneckerLeftContract B Y := by
  ext i j; simp [Finset.smul_sum, star_smul, smul_mul_assoc]

/-- Any star-preserving ring homomorphism commutes with `Matrix.kroneckerLeftContract`. -/
theorem map_kroneckerLeftContract {S : Type*} [NonUnitalNonAssocSemiring S] [Star S]
    (f : R →⋆ₙ+* S) (B : Matrix m₁ m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerLeftContract B Y).map f = kroneckerLeftContract (B.map f) (Y.map f) := by
  ext i j; simp only [map_apply, kroneckerLeftContract_apply, map_sum, map_mul, map_star]
end LeftBasic

section RightBasic
variable [Fintype n₁] [Fintype n₂]

/-- Definitional expansion of `Matrix.kroneckerRightContract`. -/
theorem kroneckerRightContract_def (A : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A Y = Matrix.of fun k l ↦ ∑ i, ∑ j, star (A i j) * Y (i, k) (j, l) := by
  rfl

@[simp, grind =] theorem kroneckerRightContract_apply (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) (k : m₁) (l : m₂) :
    kroneckerRightContract A Y k l = ∑ i, ∑ j, star (A i j) * Y (i, k) (j, l) := by rfl

/-- Right contraction equals left contraction after swapping product indices. -/
theorem kroneckerRightContract_eq_leftContract_submatrix_swap (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A Y = kroneckerLeftContract A (Y.submatrix Prod.swap Prod.swap) := by rfl

@[simp, grind =] theorem transpose_kroneckerRightContract (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerRightContract A Y)ᵀ = kroneckerRightContract Aᵀ Yᵀ := by
  ext l k; exact Finset.sum_comm

@[simp, grind =] theorem kroneckerRightContract_zero_right (A : Matrix n₁ n₂ R) :
    kroneckerRightContract A (0 : Matrix (n₁ × m₁) (n₂ × m₂) R) = 0 := by ext k l; simp

@[simp, grind =] theorem kroneckerRightContract_add_right (A : Matrix n₁ n₂ R)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A (Y₁ + Y₂) =
      kroneckerRightContract A Y₁ + kroneckerRightContract A Y₂ :=
  kroneckerLeftContract_add_right A (Y₁.submatrix Prod.swap Prod.swap)
    (Y₂.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightContract_smul_right {S : Type*} [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] (c : S) (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A (c • Y) = c • kroneckerRightContract A Y :=
  kroneckerLeftContract_smul_right c A (Y.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightContract_smul_left {S : Type*} [Star S] [Monoid S]
    [DistribMulAction S R] [StarModule S R] [IsScalarTower S R R] (c : S) (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (c • A) Y = star c • kroneckerRightContract A Y :=
  kroneckerLeftContract_smul_left c A (Y.submatrix Prod.swap Prod.swap)

/-- Any star-preserving ring homomorphism commutes with `Matrix.kroneckerRightContract`. -/
theorem map_kroneckerRightContract {S : Type*} [NonUnitalNonAssocSemiring S] [Star S]
    (f : R →⋆ₙ+* S) (A : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerRightContract A Y).map f = kroneckerRightContract (A.map f) (Y.map f) :=
  map_kroneckerLeftContract f A (Y.submatrix Prod.swap Prod.swap)
end RightBasic
end ContractDef

section ContractAddStar
variable {R n₁ n₂ m₁ m₂ : Type*} [NonUnitalNonAssocSemiring R] [StarAddMonoid R]

@[simp, grind =] theorem kroneckerLeftContract_zero_left [Fintype m₁] [Fintype m₂]
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) : kroneckerLeftContract (0 : Matrix m₁ m₂ R) Y = 0 := by
  ext i j; simp

@[simp, grind =] theorem kroneckerRightContract_zero_left [Fintype n₁] [Fintype n₂]
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) : kroneckerRightContract (0 : Matrix n₁ n₂ R) Y = 0 :=
  kroneckerLeftContract_zero_left (Y.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerLeftContract_add_left [Fintype m₁] [Fintype m₂]
    (B₁ B₂ : Matrix m₁ m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (B₁ + B₂) Y =
      kroneckerLeftContract B₁ Y + kroneckerLeftContract B₂ Y := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem kroneckerRightContract_add_left [Fintype n₁] [Fintype n₂]
    (A₁ A₂ : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (A₁ + A₂) Y =
      kroneckerRightContract A₁ Y + kroneckerRightContract A₂ Y :=
  kroneckerLeftContract_add_left A₁ A₂ (Y.submatrix Prod.swap Prod.swap)
end ContractAddStar

section ContractRing
variable {R n₁ n₂ m₁ m₂ : Type*} [NonUnitalNonAssocRing R]

section LeftRing
variable [Fintype m₁] [Fintype m₂]

@[simp, grind =] theorem kroneckerLeftContract_neg_right [Star R] (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B (-Y) = -kroneckerLeftContract B Y := by
  ext i j; simp [Finset.sum_neg_distrib]

@[simp, grind =] theorem kroneckerLeftContract_sub_right [Star R] (B : Matrix m₁ m₂ R)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract B (Y₁ - Y₂) =
      kroneckerLeftContract B Y₁ - kroneckerLeftContract B Y₂ := by
  simp only [sub_eq_add_neg, kroneckerLeftContract_add_right, kroneckerLeftContract_neg_right]

@[simp, grind =] theorem kroneckerLeftContract_neg_left [StarAddMonoid R] (B : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (-B) Y = -kroneckerLeftContract B Y := by
  ext i j; simp [Finset.sum_neg_distrib]

@[simp, grind =] theorem kroneckerLeftContract_sub_left [StarAddMonoid R] (B₁ B₂ : Matrix m₁ m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (B₁ - B₂) Y =
      kroneckerLeftContract B₁ Y - kroneckerLeftContract B₂ Y := by
  simp only [sub_eq_add_neg, kroneckerLeftContract_add_left, kroneckerLeftContract_neg_left]
end LeftRing

section RightRing
variable [Fintype n₁] [Fintype n₂]

@[simp, grind =] theorem kroneckerRightContract_neg_right [Star R] (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A (-Y) = -kroneckerRightContract A Y :=
  kroneckerLeftContract_neg_right A (Y.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightContract_sub_right [Star R] (A : Matrix n₁ n₂ R)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract A (Y₁ - Y₂) =
      kroneckerRightContract A Y₁ - kroneckerRightContract A Y₂ :=
  kroneckerLeftContract_sub_right A (Y₁.submatrix Prod.swap Prod.swap)
    (Y₂.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightContract_neg_left [StarAddMonoid R] (A : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (-A) Y = -kroneckerRightContract A Y :=
  kroneckerLeftContract_neg_left A (Y.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightContract_sub_left [StarAddMonoid R] (A₁ A₂ : Matrix n₁ n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (A₁ - A₂) Y =
      kroneckerRightContract A₁ Y - kroneckerRightContract A₂ Y :=
  kroneckerLeftContract_sub_left A₁ A₂ (Y.submatrix Prod.swap Prod.swap)
end RightRing
end ContractRing

section ContractSpecial
variable {R n₁ n₂ m₁ m₂ : Type*}

@[simp, grind =] theorem conjTranspose_kroneckerLeftContract [CommSemiring R] [StarRing R]
    [Fintype m₁] [Fintype m₂] (B : Matrix m₁ m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerLeftContract B Y)ᴴ = kroneckerLeftContract Bᴴ Yᴴ := by
  ext j i; simp only [conjTranspose_apply, kroneckerLeftContract_apply, star_sum, star_mul,
    star_star]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)

@[simp, grind =] theorem conjTranspose_kroneckerRightContract [CommSemiring R] [StarRing R]
    [Fintype n₁] [Fintype n₂] (A : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerRightContract A Y)ᴴ = kroneckerRightContract Aᴴ Yᴴ :=
  conjTranspose_kroneckerLeftContract A (Y.submatrix Prod.swap Prod.swap)

/-- `Complex.ofReal` entrywise coercion commutes with `Matrix.kroneckerLeftContract`. -/
@[simp, grind =] theorem map_ofReal_kroneckerLeftContract [Fintype m₁] [Fintype m₂]
    (B : Matrix m₁ m₂ ℝ) (Y : Matrix (n₁ × m₁) (n₂ × m₂) ℝ) :
    (kroneckerLeftContract B Y).map Complex.ofReal =
      kroneckerLeftContract (B.map Complex.ofReal) (Y.map Complex.ofReal) := by
  ext i j
  simp only [map_apply, kroneckerLeftContract_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    star_trivial, RCLike.star_def, Complex.conj_ofReal]

/-- `Complex.ofReal` entrywise coercion commutes with `Matrix.kroneckerRightContract`. -/
@[simp, grind =] theorem map_ofReal_kroneckerRightContract [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₂ ℝ) (Y : Matrix (n₁ × m₁) (n₂ × m₂) ℝ) :
    (kroneckerRightContract A Y).map Complex.ofReal =
      kroneckerRightContract (A.map Complex.ofReal) (Y.map Complex.ofReal) :=
  map_ofReal_kroneckerLeftContract A (Y.submatrix Prod.swap Prod.swap)

theorem kroneckerLeftContract_one_apply {m : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] (Y : Matrix (n₁ × m) (n₂ × m) R) (i : n₁) (j : n₂) :
    kroneckerLeftContract (1 : Matrix m m R) Y i j = ∑ k : m, Y (i, k) (j, k) := by
  simp [kroneckerLeftContract_apply, Matrix.one_apply, apply_ite star]

theorem kroneckerRightContract_one_apply {n : Type*} [Semiring R] [StarRing R]
    [Fintype n] [DecidableEq n] (Y : Matrix (n × m₁) (n × m₂) R) (k : m₁) (l : m₂) :
    kroneckerRightContract (1 : Matrix n n R) Y k l = ∑ i : n, Y (i, k) (i, l) := by
  simp [kroneckerRightContract_apply, Matrix.one_apply, apply_ite star]

/-- On square block matrices, `kroneckerLeftContract 1` recovers `Matrix.partialTraceRight`. -/
@[simp, grind =] theorem kroneckerLeftContract_one_eq_partialTraceRight {n m : Type*}
    [Semiring R] [StarRing R] [Fintype m] [DecidableEq m] (Y : Matrix (n × m) (n × m) R) :
    kroneckerLeftContract (1 : Matrix m m R) Y = partialTraceRight Y := by
  ext i j; rw [kroneckerLeftContract_one_apply, partialTraceRight_apply]

/-- On square block matrices, `kroneckerRightContract 1` recovers `Matrix.partialTraceLeft`. -/
@[simp, grind =] theorem kroneckerRightContract_one_eq_partialTraceLeft {n m : Type*}
    [Semiring R] [StarRing R] [Fintype n] [DecidableEq n] (Y : Matrix (n × m) (n × m) R) :
    kroneckerRightContract (1 : Matrix n n R) Y = partialTraceLeft Y := by
  ext k l; rw [kroneckerRightContract_one_apply, partialTraceLeft_apply]

@[simp, grind =] theorem kroneckerLeftContract_kronecker [CommSemiring R] [Star R]
    [Fintype m₁] [Fintype m₂] (B : Matrix m₁ m₂ R) (A : Matrix n₁ n₂ R) (C : Matrix m₁ m₂ R) :
    kroneckerLeftContract B (A ⊗ₖ C) = (Bᴴ * C).trace • A := by
  ext i j
  rw [kroneckerLeftContract_apply, Matrix.smul_apply, smul_eq_mul, trace, Finset.sum_comm]
  simp only [kronecker_apply, diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =] theorem kroneckerRightContract_kronecker [CommSemiring R] [Star R]
    [Fintype n₁] [Fintype n₂] (A C : Matrix n₁ n₂ R) (B : Matrix m₁ m₂ R) :
    kroneckerRightContract A (C ⊗ₖ B) = (Aᴴ * C).trace • B := by
  have hswap : (C ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ C := by
    ext ⟨k, i⟩ ⟨l, j⟩; exact mul_comm _ _
  rw [kroneckerRightContract_eq_leftContract_submatrix_swap, hswap, kroneckerLeftContract_kronecker]
end ContractSpecial

/-! ### 2. Frobenius inner product adjointness and norm multiplicativity -/

section FrobeniusEval
open scoped Matrix.Norms.Frobenius
variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜]

/-- Over `[RCLike 𝕜]`, `kroneckerLeftContract B (A ⊗ₖ C) = ⟪B, C⟫_𝕜 • A`. -/
theorem kroneckerLeftContract_kronecker_eq_inner_smul [Fintype m₁] [Fintype m₂]
    (B C : Matrix m₁ m₂ 𝕜) (A : Matrix n₁ n₂ 𝕜) :
    kroneckerLeftContract B (A ⊗ₖ C) = ⟪B, C⟫_𝕜 • A := by
  rw [kroneckerLeftContract_kronecker, frobenius_inner_eq_trace_conjTranspose_mul]

/-- Over `[RCLike 𝕜]`, `kroneckerRightContract A (C ⊗ₖ B) = ⟪A, C⟫_𝕜 • B`. -/
theorem kroneckerRightContract_kronecker_eq_inner_smul [Fintype n₁] [Fintype n₂]
    (A C : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    kroneckerRightContract A (C ⊗ₖ B) = ⟪A, C⟫_𝕜 • B := by
  rw [kroneckerRightContract_kronecker, frobenius_inner_eq_trace_conjTranspose_mul]

theorem kroneckerLeftContract_kronecker_self [Fintype m₁] [Fintype m₂]
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    kroneckerLeftContract B (A ⊗ₖ B) = (‖B‖ ^ 2 : ℝ) • A := by
  rw [kroneckerLeftContract_kronecker_eq_inner_smul, inner_self_eq_norm_sq_to_K]
  ext i j; simp [RCLike.real_smul_eq_coe_mul]

theorem kroneckerRightContract_kronecker_self [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    kroneckerRightContract A (A ⊗ₖ B) = (‖A‖ ^ 2 : ℝ) • B := by
  rw [kroneckerRightContract_kronecker_eq_inner_smul, inner_self_eq_norm_sq_to_K]
  ext k l; simp [RCLike.real_smul_eq_coe_mul]
end FrobeniusEval

section FrobeniusAdjoint
open scoped Matrix.Norms.Frobenius

private lemma frobenius_inner_smul_right_matrix {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [Fintype s]
    (c : 𝕜) (U V : Matrix r s 𝕜) : ⟪U, c • V⟫_𝕜 = c * ⟪U, V⟫_𝕜 := by
  simp only [frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_inner_real_smul_left_matrix {𝕜 r s : Type*} [RCLike 𝕜]
    [Fintype r] [Fintype s] (c : ℝ) (U V : Matrix r s 𝕜) : ⟪c • U, V⟫_𝕜 = (c : 𝕜) * ⟪U, V⟫_𝕜 := by
  simp only [frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
    map_mul, RCLike.conj_ofReal, Finset.mul_sum, mul_assoc]

private lemma ofReal_frobenius_norm_sq {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [Fintype s]
    (M : Matrix r s 𝕜) : ((‖M‖ ^ 2 : ℝ) : 𝕜) = ⟪M, M⟫_𝕜 := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma norm_le_of_sq_le_mul {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ x * c) :
    x ≤ c := by
  by_cases h0 : x = 0
  · rwa [h0]
  · rw [sq] at h; exact le_of_mul_le_mul_left h (lt_of_le_of_ne hx (Ne.symm h0))

variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Left Frobenius adjointness: `⟪A ⊗ₖ B, Y⟫_𝕜 = ⟪A, kroneckerLeftContract B Y⟫_𝕜`. -/
theorem frobenius_inner_kronecker_left (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : ⟪A ⊗ₖ B, Y⟫_𝕜 = ⟪A, kroneckerLeftContract B Y⟫_𝕜 := by
  simp only [frobenius_inner_eq_sum_conj_mul, kronecker_apply, kroneckerLeftContract_apply,
    Fintype.sum_prod_type, map_mul, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

/-- Conjugate-symmetric left Frobenius adjointness. -/
theorem frobenius_inner_kronecker_left' (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜)
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    ⟪Y, A ⊗ₖ B⟫_𝕜 = ⟪kroneckerLeftContract B Y, A⟫_𝕜 := by
  rw [← inner_conj_symm, frobenius_inner_kronecker_left, inner_conj_symm]

/-- Right Frobenius adjointness: `⟪A ⊗ₖ B, Y⟫_𝕜 = ⟪B, kroneckerRightContract A Y⟫_𝕜`. -/
theorem frobenius_inner_kronecker_right (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : ⟪A ⊗ₖ B, Y⟫_𝕜 = ⟪B, kroneckerRightContract A Y⟫_𝕜 := by
  simp only [frobenius_inner_eq_sum_conj_mul, kronecker_apply, kroneckerRightContract_apply,
    Fintype.sum_prod_type, map_mul, RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (∑ i, ∑ j, ∑ l, conj (A i j) * conj (B k l) * Y (i, k) (j, l)) =
      ∑ i, ∑ l, ∑ j, conj (A i j) * conj (B k l) * Y (i, k) (j, l) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conjugate-symmetric right Frobenius adjointness. -/
theorem frobenius_inner_kronecker_right' (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜)
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    ⟪Y, A ⊗ₖ B⟫_𝕜 = ⟪kroneckerRightContract A Y, B⟫_𝕜 := by
  rw [← inner_conj_symm, frobenius_inner_kronecker_right, inner_conj_symm]

theorem re_frobenius_inner_kronecker_left (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜)
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    RCLike.re ⟪Y, A ⊗ₖ B⟫_𝕜 = RCLike.re ⟪kroneckerLeftContract B Y, A⟫_𝕜 :=
  congr_arg RCLike.re (frobenius_inner_kronecker_left' Y A B)

theorem re_frobenius_inner_kronecker_right (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜)
    (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    RCLike.re ⟪Y, A ⊗ₖ B⟫_𝕜 = RCLike.re ⟪kroneckerRightContract A Y, B⟫_𝕜 :=
  congr_arg RCLike.re (frobenius_inner_kronecker_right' Y A B)

/-- Multiplicativity of the Frobenius inner product under Kronecker products. -/
theorem frobenius_inner_kronecker_kronecker (A₁ A₂ : Matrix n₁ n₂ 𝕜) (B₁ B₂ : Matrix m₁ m₂ 𝕜) :
    ⟪A₁ ⊗ₖ B₁, A₂ ⊗ₖ B₂⟫_𝕜 = ⟪A₁, A₂⟫_𝕜 * ⟪B₁, B₂⟫_𝕜 := by
  rw [frobenius_inner_kronecker_left, kroneckerLeftContract_kronecker_eq_inner_smul,
    frobenius_inner_smul_right_matrix, mul_comm]

/-- Squared Frobenius norm multiplicativity: `‖A ⊗ₖ B‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
@[grind =] theorem frobenius_norm_sq_kronecker (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    ‖A ⊗ₖ B‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_frobenius_norm_sq, frobenius_inner_kronecker_kronecker, ← ofReal_frobenius_norm_sq,
    ← ofReal_frobenius_norm_sq]
  push_cast; rfl

/-- Frobenius norm multiplicativity: `‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖`. -/
@[simp, grind =] theorem frobenius_norm_kronecker (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  have h := congr_arg Real.sqrt (show ‖A ⊗ₖ B‖ ^ 2 = (‖A‖ * ‖B‖) ^ 2 by
    rw [frobenius_norm_sq_kronecker, mul_pow])
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h

/-- Cauchy–Schwarz norm bound for `Matrix.kroneckerLeftContract`. -/
theorem frobenius_norm_kroneckerLeftContract_le (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : ‖kroneckerLeftContract B Y‖ ≤ ‖B‖ * ‖Y‖ :=
  norm_le_of_sq_le_mul (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
    calc ‖kroneckerLeftContract B Y‖ ^ 2
        = RCLike.re ⟪(kroneckerLeftContract B Y) ⊗ₖ B, Y⟫_𝕜 := by
          rw [frobenius_inner_kronecker_left, inner_self_eq_norm_sq]
      _ ≤ ‖(kroneckerLeftContract B Y) ⊗ₖ B‖ * ‖Y‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = ‖kroneckerLeftContract B Y‖ * (‖B‖ * ‖Y‖) := by rw [frobenius_norm_kronecker, mul_assoc]

/-- Cauchy–Schwarz norm bound for `Matrix.kroneckerRightContract`. -/
theorem frobenius_norm_kroneckerRightContract_le (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : ‖kroneckerRightContract A Y‖ ≤ ‖A‖ * ‖Y‖ :=
  norm_le_of_sq_le_mul (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
    calc ‖kroneckerRightContract A Y‖ ^ 2
        = RCLike.re ⟪A ⊗ₖ (kroneckerRightContract A Y), Y⟫_𝕜 := by
          rw [frobenius_inner_kronecker_right, inner_self_eq_norm_sq]
      _ ≤ ‖A ⊗ₖ (kroneckerRightContract A Y)‖ * ‖Y‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = ‖kroneckerRightContract A Y‖ * (‖A‖ * ‖Y‖) := by rw [frobenius_norm_kronecker]; ring
end FrobeniusAdjoint

/-! ### 3. Factorized block-slice formulas -/

section FactorizedSlice

private lemma replicateRow_single_mul {R q m₁ : Type*} [CommSemiring R] [Fintype q] [DecidableEq q]
    (M : Matrix q m₁ R) (j : q) :
    replicateRow Unit (Pi.single j (1 : R)) * M = replicateRow Unit (M j) := by
  ext ⟨⟩ a; simp [Matrix.mul_apply, Pi.single_apply]

private lemma mul_replicateCol_single {R q m₂ : Type*} [CommSemiring R] [Fintype q] [DecidableEq q]
    (M : Matrix m₂ q R) (j : q) :
    M * replicateCol Unit (Pi.single j (1 : R)) = replicateCol Unit (fun b ↦ M b j) := by
  ext b ⟨⟩; simp [Matrix.mul_apply, Pi.single_apply]

variable {R n₁ n₂ m₁ m₂ q : Type*} [CommSemiring R] [StarRing R] [Fintype q]

/-- Entrywise factorized contraction formula for `B = B_L * B_R` (no `B ≠ 0` required). -/
theorem kroneckerLeftContract_mul_apply [Fintype m₁] [Fintype m₂]
    (B_L : Matrix m₁ q R) (B_R : Matrix q m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (k : n₂) :
    kroneckerLeftContract (B_L * B_R) Y i k =
      ∑ j : q, ∑ a : m₁, ∑ b : m₂, B_Lᴴ j a * Y (i, a) (k, b) * B_Rᴴ b j := by
  calc kroneckerLeftContract (B_L * B_R) Y i k
      = ∑ a : m₁, ∑ b : m₂, ∑ j : q, (star (B_R j b) * star (B_L a j)) * Y (i, a) (k, b) := by
        simp only [kroneckerLeftContract_apply, Matrix.mul_apply, star_sum, star_mul,
          Finset.sum_mul]
    _ = ∑ a : m₁, ∑ j : q, ∑ b : m₂, B_Lᴴ j a * Y (i, a) (k, b) * B_Rᴴ b j := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          simp only [conjTranspose_apply]; ring
    _ = _ := Finset.sum_comm

/-- Entrywise factorized contraction formula for `A = A_L * A_R` (no `A ≠ 0` required). -/
theorem kroneckerRightContract_mul_apply [Fintype n₁] [Fintype n₂]
    (A_L : Matrix n₁ q R) (A_R : Matrix q n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) (a : m₁) (b : m₂) :
    kroneckerRightContract (A_L * A_R) Y a b =
      ∑ j : q, ∑ i : n₁, ∑ k : n₂, A_Lᴴ j i * Y (i, a) (k, b) * A_Rᴴ k j :=
  kroneckerLeftContract_mul_apply A_L A_R (Y.submatrix Prod.swap Prod.swap) a b

section SliceMatrix
variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Matrix-product block-slice formula for `kroneckerLeftContract (B_L * B_R) Y`. -/
theorem kroneckerLeftContract_mul_eq_sum_slice [DecidableEq n₁] [DecidableEq n₂]
    (B_L : Matrix m₁ q R) (B_R : Matrix q m₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (B_L * B_R) Y =
      ∑ j : q,
        (((1 : Matrix n₁ n₁ R) ⊗ₖ replicateRow Unit (B_Lᴴ j)) * Y *
          ((1 : Matrix n₂ n₂ R) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j))).submatrix
          (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  ext i k; rw [kroneckerLeftContract_mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ k' b, (((1 : Matrix n₁ n₁ R) ⊗ₖ replicateRow Unit (B_Lᴴ j)) * Y) (i, ()) (k', b) =
      ∑ a : m₁, B_Lᴴ j a * Y (i, a) (k', b) := fun k' b ↦ by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  symm; rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ b : m₂, ∑ k' : n₂,
          (((1 : Matrix n₁ n₁ R) ⊗ₖ replicateRow Unit (B_Lᴴ j)) * Y) (i, ()) (k', b) *
            ((1 : Matrix n₂ n₂ R) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j)) (k', b) (k, ())
      = ∑ b : m₂, (∑ a : m₁, B_Lᴴ j a * Y (i, a) (k, b)) * B_Rᴴ b j :=
        Finset.sum_congr rfl fun b _ ↦ by simp [h1, Matrix.one_apply]
    _ = ∑ b : m₂, ∑ a : m₁, B_Lᴴ j a * Y (i, a) (k, b) * B_Rᴴ b j :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _
    _ = _ := Finset.sum_comm

/-- Basis-vector block-slice formula matching `∑ j, (I ⊗ e_jᵀ B_Lᴴ) * Y * (I ⊗ B_Rᴴ e_j)`. -/
theorem kroneckerLeftContract_mul_eq_sum_single_slice [DecidableEq n₁] [DecidableEq n₂]
    [DecidableEq q] (B_L : Matrix m₁ q R) (B_R : Matrix q m₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerLeftContract (B_L * B_R) Y =
      ∑ j : q,
        (((1 : Matrix n₁ n₁ R) ⊗ₖ (replicateRow Unit (Pi.single j (1 : R)) * B_Lᴴ)) * Y *
          ((1 : Matrix n₂ n₂ R) ⊗ₖ (B_Rᴴ * replicateCol Unit (Pi.single j (1 : R))))).submatrix
          (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  rw [kroneckerLeftContract_mul_eq_sum_slice]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [replicateRow_single_mul, mul_replicateCol_single]

/-- Matrix-product block-slice formula for `kroneckerRightContract (A_L * A_R) Y`. -/
theorem kroneckerRightContract_mul_eq_sum_slice [DecidableEq m₁] [DecidableEq m₂]
    (A_L : Matrix n₁ q R) (A_R : Matrix q n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (A_L * A_R) Y =
      ∑ j : q,
        ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ R)) * Y *
          (replicateCol Unit (fun k ↦ A_Rᴴ k j) ⊗ₖ (1 : Matrix m₂ m₂ R))).submatrix
          (fun a ↦ ((), a)) (fun b ↦ ((), b)) := by
  ext a b; rw [kroneckerRightContract_mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ k b', ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ R)) * Y) ((), a) (k, b') =
      ∑ i : n₁, A_Lᴴ j i * Y (i, a) (k, b') := fun k b' ↦ by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]; symm
  calc ∑ k : n₂, ∑ b' : m₂,
          ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ R)) * Y) ((), a) (k, b') *
            (replicateCol Unit (fun k ↦ A_Rᴴ k j) ⊗ₖ (1 : Matrix m₂ m₂ R)) (k, b') ((), b)
      = ∑ k : n₂, (∑ i : n₁, A_Lᴴ j i * Y (i, a) (k, b)) * A_Rᴴ k j :=
        Finset.sum_congr rfl fun k _ ↦ by simp [h1, Matrix.one_apply]
    _ = ∑ k : n₂, ∑ i : n₁, A_Lᴴ j i * Y (i, a) (k, b) * A_Rᴴ k j :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    _ = _ := Finset.sum_comm

/-- Basis-vector block-slice formula matching `∑ j, (e_jᵀ A_Lᴴ ⊗ I) * Y * (A_Rᴴ e_j ⊗ I)`. -/
theorem kroneckerRightContract_mul_eq_sum_single_slice [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq q] (A_L : Matrix n₁ q R) (A_R : Matrix q n₂ R)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    kroneckerRightContract (A_L * A_R) Y =
      ∑ j : q,
        (((replicateRow Unit (Pi.single j (1 : R)) * A_Lᴴ) ⊗ₖ (1 : Matrix m₁ m₁ R)) * Y *
          ((A_Rᴴ * replicateCol Unit (Pi.single j (1 : R))) ⊗ₖ (1 : Matrix m₂ m₂ R))).submatrix
          (fun a ↦ ((), a)) (fun b ↦ ((), b)) := by
  rw [kroneckerRightContract_mul_eq_sum_slice]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [replicateRow_single_mul, mul_replicateCol_single]
end SliceMatrix
end FactorizedSlice

section RealLiftedSlice
variable {n₁ n₂ m₁ m₂ q : Type*} [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype q]

/-- Real-to-complex lifted left block-slice formula when `B.map Complex.ofReal = B_L * B_R`. -/
theorem map_ofReal_kroneckerLeftContract_of_eq_mul [DecidableEq n₁] [DecidableEq n₂]
    {B : Matrix m₁ m₂ ℝ} {B_L : Matrix m₁ q ℂ} {B_R : Matrix q m₂ ℂ}
    (hB : B.map Complex.ofReal = B_L * B_R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) ℝ) :
    (kroneckerLeftContract B Y).map Complex.ofReal =
      ∑ j : q,
        (((1 : Matrix n₁ n₁ ℂ) ⊗ₖ replicateRow Unit (B_Lᴴ j)) * Y.map Complex.ofReal *
          ((1 : Matrix n₂ n₂ ℂ) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j))).submatrix
          (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  rw [map_ofReal_kroneckerLeftContract, hB, kroneckerLeftContract_mul_eq_sum_slice]

/-- Real-to-complex lifted right block-slice formula when `A.map Complex.ofReal = A_L * A_R`. -/
theorem map_ofReal_kroneckerRightContract_of_eq_mul [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix n₁ n₂ ℝ} {A_L : Matrix n₁ q ℂ} {A_R : Matrix q n₂ ℂ}
    (hA : A.map Complex.ofReal = A_L * A_R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) ℝ) :
    (kroneckerRightContract A Y).map Complex.ofReal =
      ∑ j : q,
        ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ ℂ)) * Y.map Complex.ofReal *
          (replicateCol Unit (fun k ↦ A_Rᴴ k j) ⊗ₖ (1 : Matrix m₂ m₂ ℂ))).submatrix
          (fun a ↦ ((), a)) (fun b ↦ ((), b)) := by
  rw [map_ofReal_kroneckerRightContract, hA, kroneckerRightContract_mul_eq_sum_slice]
end RealLiftedSlice

/-! ### 4. Frobenius orthogonal projections onto Kronecker subspaces -/

section ProjectionDefs
open scoped Matrix.Norms.Frobenius
variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜]

section LeftProj
variable [Fintype m₁] [Fintype m₂]

/-- Left Frobenius Kronecker projection `(‖B‖ ^ 2)⁻¹ • kroneckerLeftContract B Y` (with totalized
`0⁻¹ = 0`, so `kroneckerLeftProj 0 Y = 0`). -/
noncomputable def kroneckerLeftProj (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : Matrix n₁ n₂ 𝕜 :=
  (‖B‖ ^ 2)⁻¹ • kroneckerLeftContract B Y

/-- Definitional expansion of `Matrix.kroneckerLeftProj`. -/
theorem kroneckerLeftProj_def (B : Matrix m₁ m₂ 𝕜) (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerLeftProj B Y = (‖B‖ ^ 2)⁻¹ • kroneckerLeftContract B Y := by rfl

@[simp, grind =] theorem kroneckerLeftProj_zero_left (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerLeftProj (0 : Matrix m₁ m₂ 𝕜) Y = 0 := by simp [kroneckerLeftProj_def]

@[simp, grind =] theorem kroneckerLeftProj_zero_right (B : Matrix m₁ m₂ 𝕜) :
    kroneckerLeftProj B (0 : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) = 0 := by simp [kroneckerLeftProj_def]

@[simp, grind =] theorem kroneckerLeftProj_add_right (B : Matrix m₁ m₂ 𝕜)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerLeftProj B (Y₁ + Y₂) = kroneckerLeftProj B Y₁ + kroneckerLeftProj B Y₂ := by
  simp [kroneckerLeftProj_def, smul_add]

@[simp, grind =] theorem kroneckerLeftProj_smul_right (c : 𝕜) (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerLeftProj B (c • Y) = c • kroneckerLeftProj B Y := by
  simp only [kroneckerLeftProj_def, kroneckerLeftContract_smul_right]
  exact smul_comm ((‖B‖ ^ 2)⁻¹ : ℝ) c _

/-- Unconditional scaling: `(‖B‖ ^ 2) • kroneckerLeftProj B Y = kroneckerLeftContract B Y`. -/
theorem smul_kroneckerLeftProj (B : Matrix m₁ m₂ 𝕜) (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    (‖B‖ ^ 2) • kroneckerLeftProj B Y = kroneckerLeftContract B Y := by
  by_cases hB : B = 0
  · subst hB; simp
  · rw [kroneckerLeftProj_def, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)), one_smul]

/-- Left projection recovers `A` from `A ⊗ₖ B` whenever `B ≠ 0`. -/
theorem kroneckerLeftProj_kronecker_self {B : Matrix m₁ m₂ 𝕜} (hB : B ≠ 0) (A : Matrix n₁ n₂ 𝕜) :
    kroneckerLeftProj B (A ⊗ₖ B) = A := by
  rw [kroneckerLeftProj_def, kroneckerLeftContract_kronecker_self, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)), one_smul]
end LeftProj

section RightProj
variable [Fintype n₁] [Fintype n₂]

/-- Right Frobenius Kronecker projection `(‖A‖ ^ 2)⁻¹ • kroneckerRightContract A Y` (with totalized
`0⁻¹ = 0`, so `kroneckerRightProj 0 Y = 0`). -/
noncomputable def kroneckerRightProj (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) : Matrix m₁ m₂ 𝕜 :=
  (‖A‖ ^ 2)⁻¹ • kroneckerRightContract A Y

/-- Definitional expansion of `Matrix.kroneckerRightProj`. -/
theorem kroneckerRightProj_def (A : Matrix n₁ n₂ 𝕜) (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerRightProj A Y = (‖A‖ ^ 2)⁻¹ • kroneckerRightContract A Y := by rfl

@[simp, grind =] theorem kroneckerRightProj_zero_left (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerRightProj (0 : Matrix n₁ n₂ 𝕜) Y = 0 :=
  kroneckerLeftProj_zero_left (Y.submatrix Prod.swap Prod.swap)

@[simp, grind =] theorem kroneckerRightProj_zero_right (A : Matrix n₁ n₂ 𝕜) :
    kroneckerRightProj A (0 : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) = 0 := by simp [kroneckerRightProj_def]

@[simp, grind =] theorem kroneckerRightProj_add_right (A : Matrix n₁ n₂ 𝕜)
    (Y₁ Y₂ : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerRightProj A (Y₁ + Y₂) = kroneckerRightProj A Y₁ + kroneckerRightProj A Y₂ := by
  simp [kroneckerRightProj_def, smul_add]

@[simp, grind =] theorem kroneckerRightProj_smul_right (c : 𝕜) (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerRightProj A (c • Y) = c • kroneckerRightProj A Y :=
  kroneckerLeftProj_smul_right c A (Y.submatrix Prod.swap Prod.swap)

/-- Unconditional scaling: `(‖A‖ ^ 2) • kroneckerRightProj A Y = kroneckerRightContract A Y`. -/
theorem smul_kroneckerRightProj (A : Matrix n₁ n₂ 𝕜) (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    (‖A‖ ^ 2) • kroneckerRightProj A Y = kroneckerRightContract A Y :=
  smul_kroneckerLeftProj A (Y.submatrix Prod.swap Prod.swap)

/-- Right projection recovers `B` from `A ⊗ₖ B` whenever `A ≠ 0`. -/
theorem kroneckerRightProj_kronecker_self {A : Matrix n₁ n₂ 𝕜} (hA : A ≠ 0) (B : Matrix m₁ m₂ 𝕜) :
    kroneckerRightProj A (A ⊗ₖ B) = B := by
  rw [kroneckerRightProj_def, kroneckerRightContract_kronecker_self, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)), one_smul]
end RightProj
end ProjectionDefs

section ProjectionOptimality
open scoped Matrix.Norms.Frobenius

private lemma sub_kronecker_matrix {R n₁ n₂ m₁ m₂ : Type*} [Ring R]
    (A₁ A₂ : Matrix n₁ n₂ R) (B : Matrix m₁ m₂ R) : (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩; exact sub_mul _ _ _

private lemma kronecker_sub_matrix {R n₁ n₂ m₁ m₂ : Type*} [Ring R]
    (A : Matrix n₁ n₂ R) (B₁ B₂ : Matrix m₁ m₂ R) : A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, k⟩ ⟨j, l⟩; exact mul_sub _ _ _

private lemma eq_of_norm_sq_mul_le_zero {E : Type*} [NormedAddCommGroup E] {x y : E} {c : ℝ}
    (hc : 0 < c) (h : ‖x - y‖ ^ 2 * c ≤ 0) : y = x := by
  have h0 : ‖x - y‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left h hc) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

private lemma inner_diff_eq_zero (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (y u v : E) (h₁ : ⟪y - u, v - u⟫_𝕜 = 0)
    (h₂ : ⟪y - v, v - u⟫_𝕜 = 0) : v - u = 0 := by
  have heq : v - u = (y - u) - (y - v) := by abel
  exact inner_self_eq_zero.mp <| by
    rw [congrArg (fun M ↦ ⟪M, v - u⟫_𝕜) heq, inner_sub_left, h₁, h₂, sub_zero]

private lemma eq_of_norm_mul_eq_zero {E : Type*} [NormedAddCommGroup E] {x y : E} {c : ℝ}
    (hc : c ≠ 0) (h : ‖x - y‖ * c = 0) : y = x :=
  (sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc))).symm

variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Orthogonality of the left Kronecker residual (valid unconditionally, including `B = 0`). -/
theorem frobenius_inner_sub_kroneckerLeftProj_eq_zero (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (A₁ : Matrix n₁ n₂ 𝕜) :
    ⟪Y - (kroneckerLeftProj B Y) ⊗ₖ B, A₁ ⊗ₖ B⟫_𝕜 = 0 := by
  rw [inner_sub_left, frobenius_inner_kronecker_left', frobenius_inner_kronecker_kronecker,
    inner_self_eq_norm_sq_to_K, ← smul_kroneckerLeftProj B Y,
    frobenius_inner_real_smul_left_matrix]; push_cast; ring

/-- Pythagorean identity for the left Kronecker subspace. -/
theorem frobenius_norm_sq_sub_kronecker_left (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (A₁ : Matrix n₁ n₂ 𝕜) :
    ‖Y - A₁ ⊗ₖ B‖ ^ 2 =
      ‖Y - (kroneckerLeftProj B Y) ⊗ₖ B‖ ^ 2 + ‖kroneckerLeftProj B Y - A₁‖ ^ 2 * ‖B‖ ^ 2 := by
  have hsplit : Y - A₁ ⊗ₖ B =
      (Y - (kroneckerLeftProj B Y) ⊗ₖ B) + (kroneckerLeftProj B Y - A₁) ⊗ₖ B := by
    rw [sub_kronecker_matrix]; abel
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), frobenius_inner_sub_kroneckerLeftProj_eq_zero, map_zero,
    mul_zero, add_zero, frobenius_norm_sq_kronecker]

/-- `kroneckerLeftProj B Y` minimizes `A₁ ↦ ‖Y - A₁ ⊗ₖ B‖ ^ 2` globally. -/
theorem kroneckerLeftProj_isMin_norm_sq (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (A₁ : Matrix n₁ n₂ 𝕜) :
    ‖Y - (kroneckerLeftProj B Y) ⊗ₖ B‖ ^ 2 ≤ ‖Y - A₁ ⊗ₖ B‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_kronecker_left B Y A₁]; exact le_add_of_nonneg_right (by positivity)

/-- When `B ≠ 0`, `A₁` minimizes `‖Y - · ⊗ₖ B‖ ^ 2` iff `A₁ = kroneckerLeftProj B Y`. -/
theorem kroneckerLeftProj_isMin_iff {B : Matrix m₁ m₂ 𝕜} (hB : B ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (A₁ : Matrix n₁ n₂ 𝕜) :
    (∀ A₂, ‖Y - A₁ ⊗ₖ B‖ ^ 2 ≤ ‖Y - A₂ ⊗ₖ B‖ ^ 2) ↔ A₁ = kroneckerLeftProj B Y := by
  refine ⟨fun hmin ↦ eq_of_norm_sq_mul_le_zero (sq_pos_of_pos (norm_pos_iff.mpr hB)) ?_,
    fun h ↦ by subst h; exact kroneckerLeftProj_isMin_norm_sq B Y⟩
  have := hmin (kroneckerLeftProj B Y); rw [frobenius_norm_sq_sub_kronecker_left B Y A₁] at this
  linarith

/-- Existence and uniqueness of the left Kronecker least-squares minimizer when `B ≠ 0`. -/
theorem existsUnique_kroneckerLeftProj_min {B : Matrix m₁ m₂ 𝕜} (hB : B ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ∃! A₁ : Matrix n₁ n₂ 𝕜, ∀ A₂, ‖Y - A₁ ⊗ₖ B‖ ^ 2 ≤ ‖Y - A₂ ⊗ₖ B‖ ^ 2 :=
  ⟨kroneckerLeftProj B Y, kroneckerLeftProj_isMin_norm_sq B Y,
    fun A₁ hA₁ ↦ (kroneckerLeftProj_isMin_iff hB Y A₁).mp hA₁⟩

/-- Orthogonality characterization of `kroneckerLeftProj B Y` when `B ≠ 0`. -/
theorem kroneckerLeftProj_orth_iff {B : Matrix m₁ m₂ 𝕜} (hB : B ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (A₁ : Matrix n₁ n₂ 𝕜) :
    (∀ C, ⟪Y - A₁ ⊗ₖ B, C ⊗ₖ B⟫_𝕜 = 0) ↔ A₁ = kroneckerLeftProj B Y := by
  refine ⟨fun horth ↦ eq_of_norm_mul_eq_zero (norm_ne_zero_iff.mpr hB) ?_, fun h ↦ by
    subst h; exact frobenius_inner_sub_kroneckerLeftProj_eq_zero B Y⟩
  rw [← frobenius_norm_kronecker, norm_eq_zero, sub_kronecker_matrix]
  exact inner_diff_eq_zero 𝕜 Y (A₁ ⊗ₖ B) ((kroneckerLeftProj B Y) ⊗ₖ B)
    (by rw [← sub_kronecker_matrix]; exact horth _)
    (by rw [← sub_kronecker_matrix]; exact frobenius_inner_sub_kroneckerLeftProj_eq_zero B Y _)

/-- Orthogonality of the right Kronecker residual (valid unconditionally, including `A = 0`). -/
theorem frobenius_inner_sub_kroneckerRightProj_eq_zero (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (B₁ : Matrix m₁ m₂ 𝕜) :
    ⟪Y - A ⊗ₖ (kroneckerRightProj A Y), A ⊗ₖ B₁⟫_𝕜 = 0 := by
  rw [inner_sub_left, frobenius_inner_kronecker_right', frobenius_inner_kronecker_kronecker,
    inner_self_eq_norm_sq_to_K, ← smul_kroneckerRightProj A Y,
    frobenius_inner_real_smul_left_matrix]; push_cast; ring

/-- Pythagorean identity for the right Kronecker subspace. -/
theorem frobenius_norm_sq_sub_kronecker_right (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (B₁ : Matrix m₁ m₂ 𝕜) :
    ‖Y - A ⊗ₖ B₁‖ ^ 2 =
      ‖Y - A ⊗ₖ (kroneckerRightProj A Y)‖ ^ 2 + ‖A‖ ^ 2 * ‖kroneckerRightProj A Y - B₁‖ ^ 2 := by
  have hsplit : Y - A ⊗ₖ B₁ =
      (Y - A ⊗ₖ (kroneckerRightProj A Y)) + A ⊗ₖ (kroneckerRightProj A Y - B₁) := by
    rw [kronecker_sub_matrix]; abel
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), frobenius_inner_sub_kroneckerRightProj_eq_zero, map_zero,
    mul_zero, add_zero, frobenius_norm_sq_kronecker]

/-- `kroneckerRightProj A Y` minimizes `B₁ ↦ ‖Y - A ⊗ₖ B₁‖ ^ 2` globally. -/
theorem kroneckerRightProj_isMin_norm_sq (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (B₁ : Matrix m₁ m₂ 𝕜) :
    ‖Y - A ⊗ₖ (kroneckerRightProj A Y)‖ ^ 2 ≤ ‖Y - A ⊗ₖ B₁‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_kronecker_right A Y B₁]; exact le_add_of_nonneg_right (by positivity)

/-- When `A ≠ 0`, `B₁` minimizes `‖Y - A ⊗ₖ ·‖ ^ 2` iff `B₁ = kroneckerRightProj A Y`. -/
theorem kroneckerRightProj_isMin_iff {A : Matrix n₁ n₂ 𝕜} (hA : A ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (B₁ : Matrix m₁ m₂ 𝕜) :
    (∀ B₂, ‖Y - A ⊗ₖ B₁‖ ^ 2 ≤ ‖Y - A ⊗ₖ B₂‖ ^ 2) ↔ B₁ = kroneckerRightProj A Y := by
  refine ⟨fun hmin ↦ eq_of_norm_sq_mul_le_zero (sq_pos_of_pos (norm_pos_iff.mpr hA)) ?_,
    fun h ↦ by subst h; exact kroneckerRightProj_isMin_norm_sq A Y⟩
  have := hmin (kroneckerRightProj A Y); rw [frobenius_norm_sq_sub_kronecker_right A Y B₁] at this
  linarith

/-- Existence and uniqueness of the right Kronecker least-squares minimizer when `A ≠ 0`. -/
theorem existsUnique_kroneckerRightProj_min {A : Matrix n₁ n₂ 𝕜} (hA : A ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ∃! B₁ : Matrix m₁ m₂ 𝕜, ∀ B₂, ‖Y - A ⊗ₖ B₁‖ ^ 2 ≤ ‖Y - A ⊗ₖ B₂‖ ^ 2 :=
  ⟨kroneckerRightProj A Y, kroneckerRightProj_isMin_norm_sq A Y,
    fun B₁ hB₁ ↦ (kroneckerRightProj_isMin_iff hA Y B₁).mp hB₁⟩

/-- Orthogonality characterization of `kroneckerRightProj A Y` when `A ≠ 0`. -/
theorem kroneckerRightProj_orth_iff {A : Matrix n₁ n₂ 𝕜} (hA : A ≠ 0)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (B₁ : Matrix m₁ m₂ 𝕜) :
    (∀ C, ⟪Y - A ⊗ₖ B₁, A ⊗ₖ C⟫_𝕜 = 0) ↔ B₁ = kroneckerRightProj A Y := by
  refine ⟨fun horth ↦ eq_of_norm_mul_eq_zero (norm_ne_zero_iff.mpr hA) ?_, fun h ↦ by
    subst h; exact frobenius_inner_sub_kroneckerRightProj_eq_zero A Y⟩
  rw [mul_comm, ← frobenius_norm_kronecker, norm_eq_zero, kronecker_sub_matrix]
  exact inner_diff_eq_zero 𝕜 Y (A ⊗ₖ B₁) (A ⊗ₖ (kroneckerRightProj A Y))
    (by rw [← kronecker_sub_matrix]; exact horth _)
    (by rw [← kronecker_sub_matrix]; exact frobenius_inner_sub_kroneckerRightProj_eq_zero A Y _)
end ProjectionOptimality

/-! ### 5. Continuous linear maps, Fréchet derivatives, and gradient chain rules -/

section ContinuousLinearMaps
open scoped Matrix.Norms.Frobenius
variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Left Kronecker embedding `A ↦ A ⊗ₖ B` as a continuous `𝕜`-linear map. -/
noncomputable def kroneckerLeftCLM (B : Matrix m₁ m₂ 𝕜) :
    Matrix n₁ n₂ 𝕜 →L[𝕜] Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A ⊗ₖ B, map_add' := fun A₁ A₂ ↦ add_kronecker A₁ A₂ B,
      map_smul' := fun c A ↦ by simp [smul_kronecker] }
    ‖B‖ fun A ↦ by simp [frobenius_norm_kronecker, mul_comm]

/-- Right Kronecker embedding `B ↦ A ⊗ₖ B` as a continuous `𝕜`-linear map. -/
noncomputable def kroneckerRightCLM (A : Matrix n₁ n₂ 𝕜) :
    Matrix m₁ m₂ 𝕜 →L[𝕜] Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A ⊗ₖ B, map_add' := fun B₁ B₂ ↦ kronecker_add A B₁ B₂,
      map_smul' := fun c B ↦ by simp [kronecker_smul] }
    ‖A‖ fun B ↦ by simp [frobenius_norm_kronecker]

/-- Left contraction `Y ↦ kroneckerLeftContract B Y` as a continuous `𝕜`-linear map. -/
noncomputable def kroneckerLeftContractCLM (B : Matrix m₁ m₂ 𝕜) :
    Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 →L[𝕜] Matrix n₁ n₂ 𝕜 :=
  LinearMap.mkContinuous
    { toFun := kroneckerLeftContract B, map_add' := kroneckerLeftContract_add_right B,
      map_smul' := fun c Y ↦ by simp }
    ‖B‖ fun Y ↦ frobenius_norm_kroneckerLeftContract_le B Y

/-- Right contraction `Y ↦ kroneckerRightContract A Y` as a continuous `𝕜`-linear map. -/
noncomputable def kroneckerRightContractCLM (A : Matrix n₁ n₂ 𝕜) :
    Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 →L[𝕜] Matrix m₁ m₂ 𝕜 :=
  LinearMap.mkContinuous
    { toFun := kroneckerRightContract A, map_add' := kroneckerRightContract_add_right A,
      map_smul' := fun c Y ↦ by simp }
    ‖A‖ fun Y ↦ frobenius_norm_kroneckerRightContract_le A Y

/-- Frobenius inner-product functional `Δ ↦ ⟪G, Δ⟫_𝕜` over standard `Matrix.module`. -/
noncomputable def frobeniusInnerCLM {r s : Type*} [Fintype r] [Fintype s]
    (G : Matrix r s 𝕜) : Matrix r s 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫_𝕜, map_add' := fun Δ₁ Δ₂ ↦ inner_add_right G Δ₁ Δ₂,
      map_smul' := fun c Δ ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          frobenius_inner_smul_right_matrix c G Δ }
    ‖G‖ fun Δ ↦ norm_inner_le_norm G Δ

/-- Real-part Frobenius inner-product functional `Δ ↦ RCLike.re ⟪G, Δ⟫_𝕜`. -/
noncomputable def frobeniusReInnerCLM {r s : Type*} [Fintype r] [Fintype s]
    (G : Matrix r s 𝕜) : Matrix r s 𝕜 →L[ℝ] ℝ :=
  RCLike.reCLM.comp ((frobeniusInnerCLM G).restrictScalars ℝ)

@[simp, grind =] theorem kroneckerLeftCLM_apply (B : Matrix m₁ m₂ 𝕜) (A : Matrix n₁ n₂ 𝕜) :
    kroneckerLeftCLM B A = A ⊗ₖ B := by rfl

@[simp, grind =] theorem kroneckerRightCLM_apply (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜) :
    kroneckerRightCLM A B = A ⊗ₖ B := by rfl

@[simp, grind =] theorem kroneckerLeftContractCLM_apply (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerLeftContractCLM B Y = kroneckerLeftContract B Y := by rfl

@[simp, grind =] theorem kroneckerRightContractCLM_apply (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    kroneckerRightContractCLM A Y = kroneckerRightContract A Y := by rfl

@[simp, grind =] theorem frobeniusInnerCLM_apply {r s : Type*} [Fintype r] [Fintype s]
    (G Δ : Matrix r s 𝕜) : frobeniusInnerCLM G Δ = ⟪G, Δ⟫_𝕜 := by rfl

@[simp, grind =] theorem frobeniusReInnerCLM_apply {r s : Type*} [Fintype r] [Fintype s]
    (G Δ : Matrix r s 𝕜) : frobeniusReInnerCLM G Δ = RCLike.re ⟪G, Δ⟫_𝕜 := by rfl

/-- Adjointness of `kroneckerLeftCLM` and `kroneckerLeftContractCLM`. -/
theorem frobenius_inner_kroneckerLeftCLM (B : Matrix m₁ m₂ 𝕜) (A : Matrix n₁ n₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ⟪kroneckerLeftCLM B A, Y⟫_𝕜 = ⟪A, kroneckerLeftContractCLM B Y⟫_𝕜 :=
  frobenius_inner_kronecker_left A B Y

/-- Adjointness of `kroneckerRightCLM` and `kroneckerRightContractCLM`. -/
theorem frobenius_inner_kroneckerRightCLM (A : Matrix n₁ n₂ 𝕜) (B : Matrix m₁ m₂ 𝕜)
    (Y : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ⟪kroneckerRightCLM A B, Y⟫_𝕜 = ⟪B, kroneckerRightContractCLM A Y⟫_𝕜 :=
  frobenius_inner_kronecker_right A B Y
end ContinuousLinearMaps

section GradientChainRules
open scoped Matrix.Norms.Frobenius
variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜]

/-- Bridge between standard `HasFDerivAt` (under `Matrix.module`) and `HasGradientAt`. -/
theorem hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM {r s : Type*} [Fintype r] [Fintype s]
    {F : Matrix r s 𝕜 → 𝕜} {G X : Matrix r s 𝕜} :
    HasGradientAt F G X ↔ HasFDerivAt F (frobeniusInnerCLM G) X := by
  rw [hasGradientAt_iff_isLittleO]; simp_rw [← frobeniusInnerCLM_apply G]
  exact (@hasFDerivAt_iff_isLittleO 𝕜 _ (Matrix r s 𝕜) frobeniusSeminormedAddCommGroup
    frobeniusNormedSpace 𝕜 _ _ F (frobeniusInnerCLM G) X).symm

/-- Any function differentiable at `X` (under `Matrix.module`) satisfies
`HasGradientAt F (gradient F X) X`. -/
theorem hasGradientAt_of_differentiableAt {r s : Type*} [Fintype r] [Fintype s]
    {F : Matrix r s 𝕜 → 𝕜} {X : Matrix r s 𝕜} (hF : DifferentiableAt 𝕜 F X) :
    HasGradientAt F (gradient F X) X := by
  classical
  obtain ⟨L, hL⟩ := hF
  let G : Matrix r s 𝕜 := Matrix.of fun i j ↦ star (L (Matrix.single i j 1))
  have hLG : L = frobeniusInnerCLM G := by
    ext Δ
    have hΔ : Δ = ∑ i : r, ∑ j : s, Δ i j • Matrix.single i j (1 : 𝕜) := by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hΔ]
    simp only [map_sum, map_smul, smul_eq_mul, frobeniusInnerCLM_apply,
      frobenius_inner_eq_sum_conj_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [G, RCLike.star_def, mul_comm]
  have hG := hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hLG ▸ hL); rwa [hG.gradient]

/-- Any function with a Frobenius gradient at `X` is differentiable at `X`. -/
theorem differentiableAt_of_hasGradientAt {r s : Type*} [Fintype r] [Fintype s]
    {F : Matrix r s 𝕜 → 𝕜} {G X : Matrix r s 𝕜} (hF : HasGradientAt F G X) :
    DifferentiableAt 𝕜 F X :=
  (hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp hF).differentiableAt

/-- Differentiability of `A₁ ↦ F (A₁ ⊗ₖ B)` at `A` (no `B ≠ 0` required). -/
theorem differentiableAt_comp_kronecker_left [Finite n₁] [Finite n₂] [Finite m₁] [Finite m₂]
    {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜} {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜}
    (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    DifferentiableAt 𝕜 (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B)) A := by
  cases nonempty_fintype n₁; cases nonempty_fintype n₂; cases nonempty_fintype m₁
  cases nonempty_fintype m₂; exact hF.comp A (kroneckerLeftCLM B).differentiableAt

/-- Differentiability of `B₁ ↦ F (A ⊗ₖ B₁)` at `B` (no `A ≠ 0` required). -/
theorem differentiableAt_comp_kronecker_right [Finite n₁] [Finite n₂] [Finite m₁] [Finite m₂]
    {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜} {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜}
    (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    DifferentiableAt 𝕜 (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁)) B := by
  cases nonempty_fintype n₁; cases nonempty_fintype n₂; cases nonempty_fintype m₁
  cases nonempty_fintype m₂; exact hF.comp B (kroneckerRightCLM A).differentiableAt

variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- Unconditional gradient chain rule for `A₁ ↦ F (A₁ ⊗ₖ B)` over `[RCLike 𝕜]`. -/
theorem hasGradientAt_comp_kronecker_left
    {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜} {G : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : HasGradientAt F G (A ⊗ₖ B)) :
    HasGradientAt (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B)) (kroneckerLeftContract B G) A := by
  rw [hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hF ⊢
  refine (hF.comp A (kroneckerLeftCLM B).hasFDerivAt).congr_fderiv ?_
  ext ΔA; exact frobenius_inner_kronecker_left' G ΔA B

/-- Unconditional gradient chain rule for `B₁ ↦ F (A ⊗ₖ B₁)` over `[RCLike 𝕜]`. -/
theorem hasGradientAt_comp_kronecker_right
    {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜} {G : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : HasGradientAt F G (A ⊗ₖ B)) :
    HasGradientAt (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁)) (kroneckerRightContract A G) B := by
  rw [hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hF ⊢
  refine (hF.comp B (kroneckerRightCLM A).hasFDerivAt).congr_fderiv ?_
  ext ΔB; exact frobenius_inner_kronecker_right' G A ΔB

/-- Unconditional gradient formula for `A₁ ↦ F (A₁ ⊗ₖ B)` at `A`. -/
theorem gradient_comp_kronecker_left {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    gradient (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B)) A =
      kroneckerLeftContract B (gradient F (A ⊗ₖ B)) :=
  (hasGradientAt_comp_kronecker_left (hasGradientAt_of_differentiableAt hF)).gradient

/-- Unconditional gradient formula for `B₁ ↦ F (A ⊗ₖ B₁)` at `B`. -/
theorem gradient_comp_kronecker_right {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    gradient (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁)) B =
      kroneckerRightContract A (gradient F (A ⊗ₖ B)) :=
  (hasGradientAt_comp_kronecker_right (hasGradientAt_of_differentiableAt hF)).gradient

/-- Projection-scaling form of the left gradient chain rule (unconditional). -/
theorem gradient_comp_kronecker_left_eq_smul_proj {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    gradient (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B)) A =
      (‖B‖ ^ 2) • kroneckerLeftProj B (gradient F (A ⊗ₖ B)) := by
  rw [gradient_comp_kronecker_left hF, smul_kroneckerLeftProj]

/-- Projection-scaling form of the right gradient chain rule (unconditional). -/
theorem gradient_comp_kronecker_right_eq_smul_proj {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) :
    gradient (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁)) B =
      (‖A‖ ^ 2) • kroneckerRightProj A (gradient F (A ⊗ₖ B)) := by
  rw [gradient_comp_kronecker_right hF, smul_kroneckerRightProj]

/-- Factorized block-slice gradient formula over `[RCLike 𝕜]` when `B = B_L * B_R`. -/
theorem gradient_comp_kronecker_left_eq_sum_slice {q : Type*} [Fintype q]
    [DecidableEq n₁] [DecidableEq n₂] {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} {B_L : Matrix m₁ q 𝕜} {B_R : Matrix q m₂ 𝕜}
    (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) (hB : B = B_L * B_R) :
    gradient (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B)) A =
      ∑ j : q,
        (((1 : Matrix n₁ n₁ 𝕜) ⊗ₖ replicateRow Unit (B_Lᴴ j)) * gradient F (A ⊗ₖ B) *
          ((1 : Matrix n₂ n₂ 𝕜) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j))).submatrix
          (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  rw [gradient_comp_kronecker_left hF, hB, kroneckerLeftContract_mul_eq_sum_slice]

/-- Factorized block-slice gradient formula over `[RCLike 𝕜]` when `A = A_L * A_R`. -/
theorem gradient_comp_kronecker_right_eq_sum_slice {q : Type*} [Fintype q]
    [DecidableEq m₁] [DecidableEq m₂] {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → 𝕜}
    {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜} {A_L : Matrix n₁ q 𝕜} {A_R : Matrix q n₂ 𝕜}
    (hF : DifferentiableAt 𝕜 F (A ⊗ₖ B)) (hA : A = A_L * A_R) :
    gradient (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁)) B =
      ∑ j : q,
        ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ 𝕜)) * gradient F (A ⊗ₖ B) *
          (replicateCol Unit (fun k ↦ A_Rᴴ k j) ⊗ₖ (1 : Matrix m₂ m₂ 𝕜))).submatrix
          (fun a ↦ ((), a)) (fun b ↦ ((), b)) := by
  rw [gradient_comp_kronecker_right hF, hA, kroneckerRightContract_mul_eq_sum_slice]

/-- Real-to-complex lifted left gradient formula when `B.map Complex.ofReal = B_L * B_R`. -/
theorem map_ofReal_gradient_comp_kronecker_left_eq_sum_slice {q : Type*} [Fintype q]
    [DecidableEq n₁] [DecidableEq n₂] {F : Matrix (n₁ × m₁) (n₂ × m₂) ℝ → ℝ}
    {A : Matrix n₁ n₂ ℝ} {B : Matrix m₁ m₂ ℝ} {B_L : Matrix m₁ q ℂ} {B_R : Matrix q m₂ ℂ}
    (hF : DifferentiableAt ℝ F (A ⊗ₖ B)) (hB : B.map Complex.ofReal = B_L * B_R) :
    (gradient (fun A₁ : Matrix n₁ n₂ ℝ ↦ F (A₁ ⊗ₖ B)) A).map Complex.ofReal =
      ∑ j : q,
        (((1 : Matrix n₁ n₁ ℂ) ⊗ₖ replicateRow Unit (B_Lᴴ j)) *
          (gradient F (A ⊗ₖ B)).map Complex.ofReal *
          ((1 : Matrix n₂ n₂ ℂ) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j))).submatrix
          (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  rw [gradient_comp_kronecker_left hF, map_ofReal_kroneckerLeftContract_of_eq_mul hB]

/-- Real-to-complex lifted right gradient formula when `A.map Complex.ofReal = A_L * A_R`. -/
theorem map_ofReal_gradient_comp_kronecker_right_eq_sum_slice {q : Type*} [Fintype q]
    [DecidableEq m₁] [DecidableEq m₂] {F : Matrix (n₁ × m₁) (n₂ × m₂) ℝ → ℝ}
    {A : Matrix n₁ n₂ ℝ} {B : Matrix m₁ m₂ ℝ} {A_L : Matrix n₁ q ℂ} {A_R : Matrix q n₂ ℂ}
    (hF : DifferentiableAt ℝ F (A ⊗ₖ B)) (hA : A.map Complex.ofReal = A_L * A_R) :
    (gradient (fun B₁ : Matrix m₁ m₂ ℝ ↦ F (A ⊗ₖ B₁)) B).map Complex.ofReal =
      ∑ j : q,
        ((replicateRow Unit (A_Lᴴ j) ⊗ₖ (1 : Matrix m₁ m₁ ℂ)) *
          (gradient F (A ⊗ₖ B)).map Complex.ofReal *
          (replicateCol Unit (fun k ↦ A_Rᴴ k j) ⊗ₖ (1 : Matrix m₂ m₂ ℂ))).submatrix
          (fun a ↦ ((), a)) (fun b ↦ ((), b)) := by
  rw [gradient_comp_kronecker_right hF, map_ofReal_kroneckerRightContract_of_eq_mul hA]

/-- Real-differentiable chain rule on `[RCLike 𝕜]` (in particular `ℂ`) for the left slice. -/
theorem hasFDerivAt_re_inner_comp_kronecker_left {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → ℝ}
    {G : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜} {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜}
    (hF : HasFDerivAt F (frobeniusReInnerCLM G) (A ⊗ₖ B)) :
    HasFDerivAt (fun A₁ : Matrix n₁ n₂ 𝕜 ↦ F (A₁ ⊗ₖ B))
      (frobeniusReInnerCLM (kroneckerLeftContract B G)) A := by
  refine (hF.comp A ((kroneckerLeftCLM B).restrictScalars ℝ).hasFDerivAt).congr_fderiv ?_
  ext ΔA; exact re_frobenius_inner_kronecker_left G ΔA B

/-- Real-differentiable chain rule on `[RCLike 𝕜]` (in particular `ℂ`) for the right slice. -/
theorem hasFDerivAt_re_inner_comp_kronecker_right {F : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜 → ℝ}
    {G : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜} {A : Matrix n₁ n₂ 𝕜} {B : Matrix m₁ m₂ 𝕜}
    (hF : HasFDerivAt F (frobeniusReInnerCLM G) (A ⊗ₖ B)) :
    HasFDerivAt (fun B₁ : Matrix m₁ m₂ 𝕜 ↦ F (A ⊗ₖ B₁))
      (frobeniusReInnerCLM (kroneckerRightContract A G)) B := by
  refine (hF.comp B ((kroneckerRightCLM A).restrictScalars ℝ).hasFDerivAt).congr_fderiv ?_
  ext ΔB; exact re_frobenius_inner_kronecker_right G A ΔB
end GradientChainRules

/-! ### 6. Concrete `Fin 2` witnesses and zero-factor sharpness -/

section Witnesses
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]; simp [Matrix.one_apply]

private lemma two_smul_real {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    (2 : ℝ) • x = x + x := by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

/-- Concrete `Fin 2` witness with nonzero factor `B = 1`: verifies contraction, projection,
and uniqueness of the Frobenius least-squares minimizer. -/
theorem kroneckerLeftProj_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    B ≠ 0 ∧ kroneckerLeftContract B (A ⊗ₖ B) = (2 : ℝ) • A ∧ kroneckerLeftProj B (A ⊗ₖ B) = A ∧
      (∀ A₁ : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ A₂, ‖A ⊗ₖ B - A₁ ⊗ₖ B‖ ^ 2 ≤ ‖A ⊗ₖ B - A₂ ⊗ₖ B‖ ^ 2) ↔ A₁ = A) := by
  intro A B; have hB : B ≠ 0 := one_ne_zero
  have hproj : kroneckerLeftProj B (A ⊗ₖ B) = A := kroneckerLeftProj_kronecker_self hB A
  refine ⟨hB, by rw [kroneckerLeftContract_kronecker_self, frobenius_norm_sq_one_fin_two], hproj,
    fun A₁ ↦ by simpa [hproj] using kroneckerLeftProj_isMin_iff hB (A ⊗ₖ B) A₁⟩

/-- Concrete `Fin 2` gradient witness for `F X = ‖X - 0‖ ^ 2` at `A = B = 1`. -/
theorem gradient_comp_kronecker_fin_two_witness :
    let F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → ℝ := fun X ↦ ‖X - 0‖ ^ 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    gradient (fun A₁ ↦ F (A₁ ⊗ₖ B)) A = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro F A B
  have hF := TauCeti.hasGradientAt_norm_sq_sub (0 : Matrix _ _ ℝ) (A ⊗ₖ B)
  rw [sub_zero, @two_smul_real _ _ frobeniusInnerProductSpace.toNormedSpace.toModule] at hF
  rw [(hasGradientAt_comp_kronecker_left hF).gradient, kroneckerLeftContract_add_right,
    kroneckerLeftContract_kronecker_self, frobenius_norm_sq_one_fin_two]
  ext i j; simp [A, Matrix.smul_apply]; ring

/-- Concrete `Fin 2` complex-factorization witness with genuinely non-real factors
`B_L = i • 1`, `B_R = (-i) • 1`. -/
theorem kroneckerLeftContract_complex_factor_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B_L : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B_R : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    B.map Complex.ofReal = B_L * B_R ∧
      (kroneckerLeftContract B Y).map Complex.ofReal = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (kroneckerLeftContract B Y).map Complex.ofReal =
        ∑ j : Fin 2,
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ replicateRow Unit (B_Lᴴ j)) *
            Y.map Complex.ofReal *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ replicateCol Unit (fun b ↦ B_Rᴴ b j))).submatrix
            (fun i ↦ (i, ())) (fun k ↦ (k, ())) := by
  intro B B_L B_R Y
  have hfac : B.map Complex.ofReal = B_L * B_R := by
    have hmul : B_L * B_R = 1 := by
      simp only [B_L, B_R, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul]
      norm_num [Complex.I_sq]
    rw [hmul]; ext i j; by_cases h : i = j <;> simp [B, Matrix.one_apply, h]
  refine ⟨hfac, ?_, map_ofReal_kroneckerLeftContract_of_eq_mul hfac Y⟩
  ext i j
  simp only [B, Y, map_apply, kroneckerLeftContract_one_apply, Matrix.one_apply, Prod.mk.injEq,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Zero-factor `Fin 2` witness confirming the gradient chain rule holds unconditionally at
`B = 0`. -/
theorem gradient_comp_kronecker_zero_fin_two_witness :
    let F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → ℝ := fun X ↦ ‖X - 1‖ ^ 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    gradient (fun A₁ ↦ F (A₁ ⊗ₖ B)) A = 0 ∧
      gradient (fun A₁ ↦ F (A₁ ⊗ₖ B)) A = kroneckerLeftContract B (gradient F (A ⊗ₖ B)) := by
  intro F A B
  have hchain := gradient_comp_kronecker_left <| differentiableAt_of_hasGradientAt <|
    TauCeti.hasGradientAt_norm_sq_sub (1 : Matrix _ _ ℝ) (A ⊗ₖ B)
  exact ⟨by rw [hchain]; simp [B], hchain⟩

/-- Sharpness witness for `B ≠ 0` in least-squares uniqueness: when `B = 0` on `Fin 2`, two
distinct matrices (`0` and `1`) both minimize `A₁ ↦ ‖Y - A₁ ⊗ₖ 0‖ ^ 2`. -/
theorem not_unique_lsq_minimizer_zero_fin_two_witness :
    let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ, A₁ ≠ A₂ ∧
      (∀ C, ‖Y - A₁ ⊗ₖ B‖ ^ 2 ≤ ‖Y - C ⊗ₖ B‖ ^ 2) ∧
      (∀ C, ‖Y - A₂ ⊗ₖ B‖ ^ 2 ≤ ‖Y - C ⊗ₖ B‖ ^ 2) :=
  ⟨0, 1, zero_ne_one, fun _ ↦ by simp, fun _ ↦ by simp⟩
end Witnesses

end Matrix
