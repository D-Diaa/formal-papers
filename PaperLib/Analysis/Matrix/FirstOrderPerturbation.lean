module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# First-Order Non-Hermitian Matrix Perturbation and Bamieh Homotopy Continuation

This module develops finite-dimensional non-Hermitian diagonalizable first-order eigenpair
perturbation theory (Bamieh's Hadamard-product expansion, exact commutator cancellation,
reduced-resolvent column/row identities, quantitative second-order eigenvalue error bounds, and
multi-step Euler homotopy continuation) on `Matrix n n 𝕜`:

1. **Cauchy spectral-gap matrix and first-order Bamieh triplet**: `Matrix.cauchyGapMatrix`,
   `Matrix.firstOrderModalCoeff`, `Matrix.firstOrderModalSkew`, `Matrix.firstOrderEigvals`,
   `Matrix.firstOrderEigvalMatrix`, `Matrix.firstOrderRightVecs`, `Matrix.firstOrderLeftVecs`,
   and exact algebraic identities for commutator cancellation, biorthogonality residuals, matrix
   reconstruction, and left/right eigenpair residuals.
2. **Reduced resolvent correspondence and second-order error bounds**: `Matrix.simpleRankOneProj`,
   `Matrix.simpleReducedResolvent`, column/row identities, asymptotic `O(a²)` residuals at
   `𝓝 (0 : 𝕜)`, exact Schur–Feshbach identity, and quantitative second-order eigenpair bounds.
3. **Multi-step Bamieh Euler homotopy continuation**: `Matrix.bamiehStep`, `Matrix.bamiehIter`,
   and global `O(m⁻¹)` convergence bounds after `m` steps of size `a = (m : 𝕜)⁻¹`.
4. **Concrete witnesses**: a `2 × 2` real non-normal witness and a repeated-eigenvalue sharpness
   counterexample.

## Main declarations

- `Matrix.cauchyGapMatrix`, `Matrix.firstOrderModalCoeff`, `Matrix.firstOrderModalSkew`,
  `Matrix.firstOrderEigvals`, `Matrix.firstOrderEigvalMatrix`, `Matrix.firstOrderRightVecs`,
  `Matrix.firstOrderLeftVecs`, `Matrix.diagonal_mul_firstOrderModalSkew_sub`,
  `Matrix.firstOrderRightVecs_mul_firstOrderLeftVecs`,
  `Matrix.firstOrderLeftVecs_mul_firstOrderRightVecs`, `Matrix.firstOrderApproxMatrix_sub`,
  `Matrix.firstOrderRightEigenResidual_eq`, `Matrix.firstOrderLeftEigenResidual_eq`.
- `Matrix.simpleRankOneProj`, `Matrix.simpleReducedResolvent`,
  `Matrix.firstOrderRightVecs_mulVec_single`, `Matrix.vecMul_firstOrderLeftVecs_single`,
  `Matrix.firstOrderLeftVecs_mul_firstOrderRightVecs_sub_one_isBigO_sq`,
  `Matrix.firstOrderApproxMatrix_sub_isBigO_sq`, `Matrix.firstOrderRightEigenResidual_isBigO_sq`,
  `Matrix.eigenvalue_sub_firstOrderEigvals_eq`, `Matrix.norm_eigenvalue_sub_firstOrderEigvals_le`,
  `Matrix.norm_eigenvalue_sub_firstOrderEigvals_le_of_gap`.
- `Matrix.bamiehStep`, `Matrix.bamiehIter`, `Matrix.bamiehIter_rightMulLeft_bound`,
  `Matrix.bamiehIter_biorthog_bound`, `Matrix.bamiehIter_approx_bound`,
  `Matrix.bamiehIter_convergence`, `Matrix.firstOrderPerturbation_twoByTwo_witness`,
  `Matrix.firstOrderPerturbation_repeatedEig_counterexample`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Matrix

/-! ### Cauchy spectral-gap matrix and first-order Bamieh triplet -/

section CauchyGap

variable {n 𝕜 : Type*} [DecidableEq n]

/-- The Cauchy spectral-gap matrix `Π^{+◦}` associated with `lam : n → 𝕜`: zeros on the diagonal
and `(lam i - lam j)⁻¹` off the diagonal. -/
def cauchyGapMatrix [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] (lam : n → 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if i = j then 0 else (lam i - lam j)⁻¹

/-- Definitional expansion of `Matrix.cauchyGapMatrix`. -/
theorem cauchyGapMatrix_def [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] (lam : n → 𝕜) :
    cauchyGapMatrix lam = Matrix.of fun i j ↦ if i = j then 0 else (lam i - lam j)⁻¹ := by rfl

/-- Entrywise evaluation of `Matrix.cauchyGapMatrix`. -/
@[simp, grind =] theorem cauchyGapMatrix_apply [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] (lam : n → 𝕜) (i j : n) :
    cauchyGapMatrix lam i j = if i = j then 0 else (lam i - lam j)⁻¹ := by rfl

/-- Diagonal entries of `Matrix.cauchyGapMatrix` vanish. -/
theorem cauchyGapMatrix_apply_diag [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] (lam : n → 𝕜)
    (i : n) : cauchyGapMatrix lam i i = 0 := by simp [cauchyGapMatrix_apply]

/-- Off-diagonal entries of `Matrix.cauchyGapMatrix` equal `(lam i - lam j)⁻¹`. -/
theorem cauchyGapMatrix_apply_of_ne [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] (lam : n → 𝕜) {i j : n}
    (hij : i ≠ j) : cauchyGapMatrix lam i j = (lam i - lam j)⁻¹ := by
  simp [cauchyGapMatrix_apply, hij]

/-- Skew-symmetry of `cauchyGapMatrix` under transposition:
`(cauchyGapMatrix lam)ᵀ = -cauchyGapMatrix lam`. -/
theorem cauchyGapMatrix_transpose [DivisionRing 𝕜] (lam : n → 𝕜) :
    (cauchyGapMatrix lam)ᵀ = -cauchyGapMatrix lam := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.transpose_apply, Matrix.neg_apply, cauchyGapMatrix_apply_of_ne _ (Ne.symm hij),
      cauchyGapMatrix_apply_of_ne _ hij, ← inv_neg, neg_sub]

/-- Conjugate-transpose identity for `cauchyGapMatrix`:
`(cauchyGapMatrix lam)ᴴ = -cauchyGapMatrix (star lam)`. -/
theorem cauchyGapMatrix_conjTranspose [DivisionRing 𝕜] [StarRing 𝕜] (lam : n → 𝕜) :
    (cauchyGapMatrix lam)ᴴ = -cauchyGapMatrix (star lam) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.conjTranspose_apply, Matrix.neg_apply, cauchyGapMatrix_apply_of_ne _ (Ne.symm hij),
      cauchyGapMatrix_apply_of_ne _ hij, star_inv₀, star_sub, Pi.star_apply, Pi.star_apply,
      ← inv_neg, neg_sub]

/-- First-order modal skew matrix `W = cauchyGapMatrix lam ⊙ Φ` encoding off-diagonal first-order
eigenvector mixing coefficients. -/
def firstOrderModalSkew [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] [Mul 𝕜] (lam : n → 𝕜) (Φ : Matrix n n 𝕜) :
    Matrix n n 𝕜 := cauchyGapMatrix lam ⊙ Φ

/-- Definitional expansion of `Matrix.firstOrderModalSkew`. -/
theorem firstOrderModalSkew_def [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] [Mul 𝕜] (lam : n → 𝕜)
    (Φ : Matrix n n 𝕜) : firstOrderModalSkew lam Φ = cauchyGapMatrix lam ⊙ Φ := by rfl

/-- Entrywise evaluation of `Matrix.firstOrderModalSkew`. -/
@[simp, grind =] theorem firstOrderModalSkew_apply [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] [Mul 𝕜] (lam : n → 𝕜)
    (Φ : Matrix n n 𝕜) (i j : n) :
    firstOrderModalSkew lam Φ i j = (if i = j then 0 else (lam i - lam j)⁻¹) * Φ i j := by rfl

/-- Diagonal entries of `Matrix.firstOrderModalSkew` vanish. -/
theorem firstOrderModalSkew_apply_diag [MulZeroClass 𝕜] [Sub 𝕜] [Inv 𝕜]
    (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (i : n) : firstOrderModalSkew lam Φ i i = 0 := by
  simp [firstOrderModalSkew_apply]

/-- Off-diagonal entries of `Matrix.firstOrderModalSkew`. -/
theorem firstOrderModalSkew_apply_of_ne [Zero 𝕜] [Sub 𝕜] [Inv 𝕜] [Mul 𝕜] (lam : n → 𝕜)
    (Φ : Matrix n n 𝕜) {i j : n} (hij : i ≠ j) :
    firstOrderModalSkew lam Φ i j = (lam i - lam j)⁻¹ * Φ i j := by
  simp [firstOrderModalSkew_apply, hij]

end CauchyGap

section FirstOrderTriplet
variable {n 𝕜 : Type*}

/-- Modal perturbation matrix `Φ = Uinv * V * U` expressing `V` in the eigenbasis `(U, Uinv)`. -/
def firstOrderModalCoeff [Fintype n] [NonUnitalNonAssocSemiring 𝕜]
    (U Uinv V : Matrix n n 𝕜) : Matrix n n 𝕜 := Uinv * V * U

/-- Definitional expansion of `Matrix.firstOrderModalCoeff`. -/
theorem firstOrderModalCoeff_def [Fintype n] [NonUnitalNonAssocSemiring 𝕜]
    (U Uinv V : Matrix n n 𝕜) : firstOrderModalCoeff U Uinv V = Uinv * V * U := by rfl

/-- First-order perturbed eigenvalue vector `λ_i + a Φ_{ii}`. -/
def firstOrderEigvals [Add 𝕜] [Mul 𝕜] (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) (i : n) : 𝕜 :=
  lam i + a * Φ i i

/-- Definitional expansion of `Matrix.firstOrderEigvals`. -/
theorem firstOrderEigvals_def [Add 𝕜] [Mul 𝕜] (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) (i : n) :
    firstOrderEigvals lam Φ a i = lam i + a * Φ i i := by rfl

/-- Evaluation formula for `Matrix.firstOrderEigvals`. -/
@[simp, grind =] theorem firstOrderEigvals_apply [Add 𝕜] [Mul 𝕜] (lam : n → 𝕜) (Φ : Matrix n n 𝕜)
    (a : 𝕜) (i : n) : firstOrderEigvals lam Φ a i = lam i + a * Φ i i := by rfl

/-- First-order perturbed diagonal eigenvalue matrix `diag(λ_i + a Φ_{ii})`. -/
def firstOrderEigvalMatrix [DecidableEq n] [Zero 𝕜] [Add 𝕜] [Mul 𝕜]
    (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) : Matrix n n 𝕜 :=
  diagonal (firstOrderEigvals lam Φ a)

/-- Definitional expansion of `Matrix.firstOrderEigvalMatrix`. -/
theorem firstOrderEigvalMatrix_def [DecidableEq n] [Zero 𝕜] [Add 𝕜] [Mul 𝕜]
    (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderEigvalMatrix lam Φ a = diagonal (fun i ↦ lam i + a * Φ i i) := by rfl

/-- Entrywise evaluation of `Matrix.firstOrderEigvalMatrix`. -/
@[simp, grind =] theorem firstOrderEigvalMatrix_apply [DecidableEq n] [Zero 𝕜] [Add 𝕜] [Mul 𝕜]
    (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) (i j : n) :
    firstOrderEigvalMatrix lam Φ a i j = if i = j then lam i + a * Φ i i else 0 := by
  simp [firstOrderEigvalMatrix_def, diagonal_apply]

/-- Decomposition `firstOrderEigvalMatrix lam Φ a = diagonal lam + a • diagonal (diag Φ)`. -/
theorem firstOrderEigvalMatrix_eq_add [DecidableEq n] [Semiring 𝕜]
    (lam : n → 𝕜) (Φ : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderEigvalMatrix lam Φ a = diagonal lam + a • diagonal (diag Φ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [firstOrderEigvalMatrix_apply, smul_eq_mul]
  · simp [firstOrderEigvalMatrix_apply, hij]

/-- First-order perturbed right eigenvector matrix `U - a • (U * W)`. -/
def firstOrderRightVecs [Fintype n] [NonUnitalNonAssocRing 𝕜] [SMul 𝕜 𝕜]
    (U W : Matrix n n 𝕜) (a : 𝕜) : Matrix n n 𝕜 := U - a • (U * W)

/-- Definitional expansion of `Matrix.firstOrderRightVecs`. -/
theorem firstOrderRightVecs_def [Fintype n] [NonUnitalNonAssocRing 𝕜] [SMul 𝕜 𝕜]
    (U W : Matrix n n 𝕜) (a : 𝕜) : firstOrderRightVecs U W a = U - a • (U * W) := by rfl

/-- Entrywise evaluation of `Matrix.firstOrderRightVecs`. -/
@[simp, grind =] theorem firstOrderRightVecs_apply [Fintype n] [NonUnitalNonAssocRing 𝕜]
    [SMul 𝕜 𝕜] (U W : Matrix n n 𝕜) (a : 𝕜) (i j : n) :
    firstOrderRightVecs U W a i j = U i j - a • (U * W) i j := by rfl

/-- First-order perturbed left eigenvector matrix `Uinv + a • (W * Uinv)`. -/
def firstOrderLeftVecs [Fintype n] [NonUnitalNonAssocSemiring 𝕜] [SMul 𝕜 𝕜]
    (Uinv W : Matrix n n 𝕜) (a : 𝕜) : Matrix n n 𝕜 := Uinv + a • (W * Uinv)

/-- Definitional expansion of `Matrix.firstOrderLeftVecs`. -/
theorem firstOrderLeftVecs_def [Fintype n] [NonUnitalNonAssocSemiring 𝕜] [SMul 𝕜 𝕜]
    (Uinv W : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderLeftVecs Uinv W a = Uinv + a • (W * Uinv) := by rfl

/-- Entrywise evaluation of `Matrix.firstOrderLeftVecs`. -/
@[simp, grind =] theorem firstOrderLeftVecs_apply [Fintype n] [NonUnitalNonAssocSemiring 𝕜]
    [SMul 𝕜 𝕜] (Uinv W : Matrix n n 𝕜) (a : 𝕜) (i j : n) :
    firstOrderLeftVecs Uinv W a i j = Uinv i j + a • (W * Uinv) i j := by rfl

end FirstOrderTriplet

/-! ### Exact algebraic identities -/

section AlgebraicIdentities
variable {n 𝕜 : Type*} [Fintype n]

/-- General right-times-left product expansion without assuming `U * Uinv = 1`. -/
theorem firstOrderRightVecs_mul_firstOrderLeftVecs_eq [CommRing 𝕜]
    (U Uinv W : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderRightVecs U W a * firstOrderLeftVecs Uinv W a =
      U * Uinv - a ^ 2 • (U * W * W * Uinv) := by
  rw [firstOrderRightVecs_def, firstOrderLeftVecs_def]
  simp only [Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
    ← sq, Matrix.mul_assoc]; abel

section WithDecidableEq
variable [DecidableEq n]

/-- **Exact commutator cancellation**: when all entries of `lam` are pairwise distinct,
`diagonal lam * W - W * diagonal lam = Φ - diagonal (diag Φ)` for
`W = firstOrderModalSkew lam Φ`. -/
theorem diagonal_mul_firstOrderModalSkew_sub [Field 𝕜] {lam : n → 𝕜}
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) (Φ : Matrix n n 𝕜) :
    diagonal lam * firstOrderModalSkew lam Φ - firstOrderModalSkew lam Φ * diagonal lam =
      Φ - diagonal (diag Φ) := by
  ext i j; rw [Matrix.sub_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hsep i j hij)
    rw [firstOrderModalSkew_apply_of_ne lam Φ hij, diagonal_apply_ne _ hij, sub_zero]
    calc lam i * ((lam i - lam j)⁻¹ * Φ i j) - (lam i - lam j)⁻¹ * Φ i j * lam j
        = (lam i - lam j) * (lam i - lam j)⁻¹ * Φ i j := by ring
      _ = Φ i j := by rw [mul_inv_cancel₀ hne, one_mul]

/-- Right-times-left biorthogonality residual when `U * Uinv = 1`. -/
theorem firstOrderRightVecs_mul_firstOrderLeftVecs [CommRing 𝕜] {U Uinv : Matrix n n 𝕜}
    (hUUinv : U * Uinv = 1) (W : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderRightVecs U W a * firstOrderLeftVecs Uinv W a = 1 - a ^ 2 • (U * W * W * Uinv) := by
  rw [firstOrderRightVecs_mul_firstOrderLeftVecs_eq, hUUinv]

/-- General left-times-right product expansion without assuming `Uinv * U = 1`. -/
theorem firstOrderLeftVecs_mul_firstOrderRightVecs_sub_one_eq [CommRing 𝕜]
    (U Uinv W : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderLeftVecs Uinv W a * firstOrderRightVecs U W a - 1 =
      (1 + a • W) * (Uinv * U - 1) * (1 - a • W) - a ^ 2 • (W * W) := by
  rw [firstOrderLeftVecs_def, firstOrderRightVecs_def]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, ← sq, Matrix.mul_assoc]; abel

/-- Left-times-right biorthogonality residual when `Uinv * U = 1`. -/
theorem firstOrderLeftVecs_mul_firstOrderRightVecs [CommRing 𝕜] {U Uinv : Matrix n n 𝕜}
    (hUinvU : Uinv * U = 1) (W : Matrix n n 𝕜) (a : 𝕜) :
    firstOrderLeftVecs Uinv W a * firstOrderRightVecs U W a = 1 - a ^ 2 • (W * W) := by
  have h := firstOrderLeftVecs_mul_firstOrderRightVecs_sub_one_eq U Uinv W a
  rw [hUinvU, sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_sub] at h
  calc _ = (firstOrderLeftVecs Uinv W a * firstOrderRightVecs U W a - 1) + 1 := by abel
    _ = 1 - a ^ 2 • (W * W) := by rw [h]; abel

private theorem firstOrder_inner_product_expansion [CommRing 𝕜]
    (Λ D W : Matrix n n 𝕜) (a : 𝕜) :
    (1 - a • W) * (Λ + a • D) * (1 + a • W) =
      Λ + a • (D + (Λ * W - W * Λ)) +
        a ^ 2 • (D * W - W * D - W * Λ * W) - a ^ 3 • (W * D * W) := by
  have hsq : a * a = a ^ 2 := (sq a).symm; have hcube : a * a ^ 2 = a ^ 3 := by ring
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, Matrix.mul_assoc, hsq, hcube]
  abel

/-- General matrix reconstruction expansion without assuming `U * Uinv = 1`. -/
theorem firstOrderApproxMatrix_sub_general [Field 𝕜] (U Uinv V : Matrix n n 𝕜) {lam : n → 𝕜}
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) (a : 𝕜) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let D := diagonal (diag Φ)
    let E' := U * Uinv - 1
    firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a * firstOrderLeftVecs Uinv W a -
        (U * diagonal lam * Uinv + a • V) =
      a • (E' * V + U * Uinv * V * E') +
        a ^ 2 • (U * (D * W - W * D - W * diagonal lam * W) * Uinv) -
        a ^ 3 • (U * (W * D * W) * Uinv) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  set D := diagonal (diag Φ); set Λ := diagonal lam; set E' := U * Uinv - 1
  have hΦ : D + (Λ * W - W * Λ) = Φ := by
    rw [diagonal_mul_firstOrderModalSkew_sub hsep Φ]; abel
  have hfactor :
      firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a * firstOrderLeftVecs Uinv W a =
        U * ((1 - a • W) * (Λ + a • D) * (1 + a • W)) * Uinv := by
    rw [firstOrderRightVecs_def, firstOrderLeftVecs_def, firstOrderEigvalMatrix_eq_add,
      show U - a • (U * W) = U * (1 - a • W) by rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm],
      show Uinv + a • (W * Uinv) = (1 + a • W) * Uinv by
        rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc]]
    simp only [Matrix.mul_assoc, Λ, D]
  have hUΦUinv : U * Φ * Uinv - V = E' * V + U * Uinv * V * E' := by
    simp only [Φ, firstOrderModalCoeff_def, E', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]; abel
  rw [hfactor, firstOrder_inner_product_expansion, hΦ]
  set M₂ := D * W - W * D - W * Λ * W; set M₃ := W * D * W
  have hexp : U * (Λ + a • Φ + a ^ 2 • M₂ - a ^ 3 • M₃) * Uinv =
      U * Λ * Uinv + a • (U * Φ * Uinv) + a ^ 2 • (U * M₂ * Uinv) - a ^ 3 • (U * M₃ * Uinv) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      mul_smul_comm, smul_mul_assoc]
  rw [hexp, ← sub_eq_zero]
  calc _ = a • (U * Φ * Uinv) - a • V - a • (E' * V + U * Uinv * V * E') := by abel
    _ = a • (U * Φ * Uinv - V) - a • (E' * V + U * Uinv * V * E') := by rw [smul_sub]
    _ = 0 := by rw [hUΦUinv, sub_self]

/-- **Exact first-order matrix approximation identity**: when `A₀ = U * diagonal lam * Uinv`,
`U * Uinv = 1`, and `lam` has pairwise distinct entries,
`Ū * Λ̄ * Ūinv - (A₀ + a • V) = a ^ 2 • (U * (D * W - W * D - W * Λ * W) * Uinv) -
 a ^ 3 • (U * (W * D * W) * Uinv)`. -/
theorem firstOrderApproxMatrix_sub [Field 𝕜] {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) (a : 𝕜) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let D := diagonal (diag Φ)
    firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a * firstOrderLeftVecs Uinv W a -
        (A₀ + a • V) =
      a ^ 2 • (U * (D * W - W * D - W * diagonal lam * W) * Uinv) -
        a ^ 3 • (U * (W * D * W) * Uinv) := by
  dsimp only; rw [hA₀]
  simpa only [hUUinv, sub_self, Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero,
    zero_add] using firstOrderApproxMatrix_sub_general U Uinv V hsep a

/-- **Exact right eigenpair residual identity**:
`(A₀ + a • V) * Ū - Ū * Λ̄ = a ^ 2 • (U * (W * D - Φ * W))`. -/
theorem firstOrderRightEigenResidual_eq [Field 𝕜] {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) (a : 𝕜) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let D := diagonal (diag Φ)
    (A₀ + a • V) * firstOrderRightVecs U W a -
        firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a =
      a ^ 2 • (U * (W * D - Φ * W)) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  set D := diagonal (diag Φ); set Λ := diagonal lam
  have hΦ : Φ = D + (Λ * W - W * Λ) := by rw [diagonal_mul_firstOrderModalSkew_sub hsep Φ]; abel
  have hA₀U : A₀ * U = U * Λ := by
    rw [hA₀, Matrix.mul_assoc, Matrix.mul_assoc, hUinvU, Matrix.mul_one]
  have hVU : V * U = U * Φ := by
    rw [show Φ = Uinv * V * U from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUinv,
      Matrix.one_mul]
  have hL : firstOrderRightVecs U W a = U * (1 - a • W) := by
    rw [firstOrderRightVecs_def, Matrix.mul_sub, Matrix.mul_one, mul_smul_comm]
  rw [hL, firstOrderEigvalMatrix_eq_add, Matrix.add_mul, smul_mul_assoc, ← Matrix.mul_assoc A₀,
    hA₀U, ← Matrix.mul_assoc V, hVU, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.mul_assoc U,
    ← mul_smul_comm, ← Matrix.mul_add, ← Matrix.mul_sub]
  have hcore : Λ * (1 - a • W) + a • (Φ * (1 - a • W)) - (1 - a • W) * (Λ + a • D) =
      a ^ 2 • (W * D - Φ * W) := by
    have hsq : a * a = a ^ 2 := (sq a).symm
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, hsq]
    rw [hΦ]; simp only [Matrix.add_mul, Matrix.sub_mul, smul_add, smul_sub]; abel
  rw [hcore, mul_smul_comm]

/-- **Exact left eigenpair residual identity**:
`Ūinv * (A₀ + a • V) - Λ̄ * Ūinv = a ^ 2 • ((W * Φ - D * W) * Uinv)`. -/
theorem firstOrderLeftEigenResidual_eq [Field 𝕜] {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) (a : 𝕜) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let D := diagonal (diag Φ)
    firstOrderLeftVecs Uinv W a * (A₀ + a • V) -
        firstOrderEigvalMatrix lam Φ a * firstOrderLeftVecs Uinv W a =
      a ^ 2 • ((W * Φ - D * W) * Uinv) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  set D := diagonal (diag Φ); set Λ := diagonal lam
  have hΦ : Φ = D + (Λ * W - W * Λ) := by rw [diagonal_mul_firstOrderModalSkew_sub hsep Φ]; abel
  have hUinvA₀ : Uinv * A₀ = Λ * Uinv := by
    rw [hA₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinvU, Matrix.one_mul]
  have hUinvV : Uinv * V = Φ * Uinv := by
    rw [show Φ = Uinv * V * U from rfl, Matrix.mul_assoc, Matrix.mul_assoc, hUUinv, Matrix.mul_one]
  have hR : firstOrderLeftVecs Uinv W a = (1 + a • W) * Uinv := by
    rw [firstOrderLeftVecs_def, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc]
  rw [hR, firstOrderEigvalMatrix_eq_add, Matrix.mul_add, mul_smul_comm, Matrix.mul_assoc _ Uinv A₀,
    hUinvA₀, Matrix.mul_assoc _ Uinv V, hUinvV, ← Matrix.mul_assoc _ Λ, ← Matrix.mul_assoc _ Φ,
    ← smul_mul_assoc, ← Matrix.add_mul, ← Matrix.mul_assoc _ _ Uinv, ← Matrix.sub_mul]
  have hcore : (1 + a • W) * Λ + a • ((1 + a • W) * Φ) - (Λ + a • D) * (1 + a • W) =
      a ^ 2 • (W * Φ - D * W) := by
    have hsq : a * a = a ^ 2 := (sq a).symm
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, hsq]
    rw [hΦ]; simp only [Matrix.mul_add, Matrix.mul_sub, smul_add, smul_sub]; abel
  rw [hcore, smul_mul_assoc]

end WithDecidableEq
end AlgebraicIdentities

/-! ### Simple reduced resolvent and exact column/row correspondence -/

section ReducedResolvent
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- The rank-one oblique spectral projector `P_α = U * diagonal (Pi.single α 1) * Uinv`. -/
def simpleRankOneProj [Semiring 𝕜] (U Uinv : Matrix n n 𝕜) (α : n) : Matrix n n 𝕜 :=
  U * diagonal (Pi.single α (1 : 𝕜)) * Uinv

/-- Definitional expansion of `Matrix.simpleRankOneProj`. -/
theorem simpleRankOneProj_def [Semiring 𝕜] (U Uinv : Matrix n n 𝕜) (α : n) :
    simpleRankOneProj U Uinv α = U * diagonal (Pi.single α (1 : 𝕜)) * Uinv := by rfl

/-- The simple reduced resolvent `R_α = U * diag(j ≠ α ↦ (λ_j - λ_α)⁻¹) * Uinv`. -/
def simpleReducedResolvent [Field 𝕜] (U Uinv : Matrix n n 𝕜) (lam : n → 𝕜) (α : n) :
    Matrix n n 𝕜 := U * diagonal (fun j ↦ if j = α then 0 else (lam j - lam α)⁻¹) * Uinv

/-- Definitional expansion of `Matrix.simpleReducedResolvent`. -/
theorem simpleReducedResolvent_def [Field 𝕜] (U Uinv : Matrix n n 𝕜) (lam : n → 𝕜) (α : n) :
    simpleReducedResolvent U Uinv lam α =
      U * diagonal (fun j ↦ if j = α then 0 else (lam j - lam α)⁻¹) * Uinv := by rfl

private theorem col_eq_mulVec_single [Semiring 𝕜] (M : Matrix n n 𝕜) (α : n) :
    M *ᵥ Pi.single α (1 : 𝕜) = fun i ↦ M i α := by
  ext i; rw [mulVec, dotProduct, Finset.sum_eq_single α]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ α) h

private theorem row_eq_single_vecMul [Semiring 𝕜] (M : Matrix n n 𝕜) (α : n) :
    Pi.single α (1 : 𝕜) ᵥ* M = M α := by
  ext k; rw [vecMul, dotProduct, Finset.sum_eq_single α]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Action of `simpleRankOneProj` on any vector `u`. -/
theorem simpleRankOneProj_mulVec [CommSemiring 𝕜] (U Uinv : Matrix n n 𝕜) (α : n) (u : n → 𝕜) :
    simpleRankOneProj U Uinv α *ᵥ u = (Uinv α ⬝ᵥ u) • (U *ᵥ Pi.single α (1 : 𝕜)) := by
  ext i
  rw [simpleRankOneProj_def, ← mulVec_mulVec, ← mulVec_mulVec, col_eq_mulVec_single,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.sum_eq_single α]
  · rw [mulVec_diagonal, Pi.single_eq_same, one_mul, mul_comm]; rfl
  · intro j _ hj; rw [mulVec_diagonal, Pi.single_eq_of_ne hj, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Left inverse property of `simpleReducedResolvent`:
`simpleReducedResolvent U Uinv lam α * (A₀ - lam α • 1) = 1 - simpleRankOneProj U Uinv α`. -/
theorem simpleReducedResolvent_mul_sub [Field 𝕜] {A₀ U Uinv : Matrix n n 𝕜} {lam : n → 𝕜} {α : n}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α) :
    simpleReducedResolvent U Uinv lam α * (A₀ - lam α • 1) = 1 - simpleRankOneProj U Uinv α := by
  have hshift : A₀ - lam α • 1 = U * diagonal (fun j ↦ lam j - lam α) * Uinv := by
    have hd : diagonal (fun j ↦ lam j - lam α) = diagonal lam - lam α • (1 : Matrix n n 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hUUinv, ← hA₀]
  have hdiag :
      diagonal (fun j ↦ (if j = α then 0 else (lam j - lam α)⁻¹) * (lam j - lam α)) =
        1 - diagonal (Pi.single α (1 : 𝕜)) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = α
      · subst hi; simp
      · simp [hi, inv_mul_cancel₀ (sub_ne_zero.mpr (hsep i hi))]
    · simp [hij]
  calc simpleReducedResolvent U Uinv lam α * (A₀ - lam α • 1)
      = U * (diagonal (fun j ↦ if j = α then 0 else (lam j - lam α)⁻¹) *
          ((Uinv * U) * diagonal (fun j ↦ lam j - lam α))) * Uinv := by
        rw [simpleReducedResolvent_def, hshift]; simp only [Matrix.mul_assoc]
    _ = U * (1 - diagonal (Pi.single α (1 : 𝕜))) * Uinv := by
        rw [hUinvU, Matrix.one_mul, diagonal_mul_diagonal, hdiag]
    _ = 1 - simpleRankOneProj U Uinv α := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUinv, ← simpleRankOneProj_def]

/-- `simpleReducedResolvent` annihilates the unperturbed right eigenvector `U *ᵥ Pi.single α 1`. -/
theorem simpleReducedResolvent_mulVec_single [Field 𝕜] {U Uinv : Matrix n n 𝕜}
    (hUinvU : Uinv * U = 1) (lam : n → 𝕜) (α : n) :
    simpleReducedResolvent U Uinv lam α *ᵥ (U *ᵥ Pi.single α (1 : 𝕜)) = 0 := by
  rw [simpleReducedResolvent_def, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUinvU,
    Matrix.mul_one, ← mulVec_mulVec]
  have hzero :
      diagonal (fun j ↦ if j = α then 0 else (lam j - lam α)⁻¹) *ᵥ Pi.single α (1 : 𝕜) = 0 := by
    ext j; rw [mulVec_diagonal]; by_cases hj : j = α <;> simp [hj]
  rw [hzero, mulVec_zero]

/-- **Column correspondence with the reduced resolvent**: column `α` of `firstOrderRightVecs U W a`
equals `u_α - a • (simpleReducedResolvent U Uinv lam α *ᵥ (V *ᵥ u_α))`. -/
theorem firstOrderRightVecs_mulVec_single [Field 𝕜] (U Uinv V : Matrix n n 𝕜) (lam : n → 𝕜)
    (a : 𝕜) (α : n) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let u₀ := U *ᵥ Pi.single α (1 : 𝕜)
    firstOrderRightVecs U W a *ᵥ Pi.single α (1 : 𝕜) =
      u₀ - a • (simpleReducedResolvent U Uinv lam α *ᵥ (V *ᵥ u₀)) := by
  dsimp only
  rw [firstOrderRightVecs_def, sub_mulVec, smul_mulVec, ← mulVec_mulVec, simpleReducedResolvent_def,
    ← mulVec_mulVec, ← mulVec_mulVec]
  congr 3; ext j
  rw [mulVec_diagonal, mulVec_mulVec, mulVec_mulVec, ← firstOrderModalCoeff_def,
    col_eq_mulVec_single, col_eq_mulVec_single]
  exact firstOrderModalSkew_apply lam (firstOrderModalCoeff U Uinv V) j α

/-- **Row correspondence with the reduced resolvent**: row `α` of `firstOrderLeftVecs Uinv W a`
equals `v_α - a • (v_α ᵥ* (V * simpleReducedResolvent U Uinv lam α))`. -/
theorem vecMul_firstOrderLeftVecs_single [Field 𝕜] (U Uinv V : Matrix n n 𝕜) (lam : n → 𝕜)
    (a : 𝕜) (α : n) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let v₀ := Uinv α
    Pi.single α (1 : 𝕜) ᵥ* firstOrderLeftVecs Uinv W a =
      v₀ - a • (v₀ ᵥ* (V * simpleReducedResolvent U Uinv lam α)) := by
  dsimp only
  rw [firstOrderLeftVecs_def, vecMul_add, vecMul_smul, row_eq_single_vecMul, sub_eq_add_neg,
    ← smul_neg]
  congr 2
  rw [← vecMul_vecMul, simpleReducedResolvent_def, ← Matrix.mul_assoc V, ← vecMul_vecMul,
    ← vecMul_vecMul, ← vecMul_vecMul, ← neg_vecMul]
  congr 1; ext j
  rw [Pi.neg_apply, vecMul_diagonal, ← row_eq_single_vecMul Uinv α, vecMul_vecMul, vecMul_vecMul,
    ← Matrix.mul_assoc Uinv V U, ← firstOrderModalCoeff_def, row_eq_single_vecMul,
    row_eq_single_vecMul, firstOrderModalSkew_apply]
  by_cases hj : j = α
  · subst hj; simp
  · simp only [hj, Ne.symm hj, ↓reduceIte]
    rw [show lam α - lam j = -(lam j - lam α) by ring, inv_neg, neg_mul, mul_comm]

/-- **Exact algebraic Schur–Feshbach equation for a perturbed simple eigenpair**: if
`(A₀ + a • V) *ᵥ u = ν • u` with `Uinv α ⬝ᵥ u = 1`, then `w = (1 - P_α) *ᵥ u` satisfies
`u = u₀ + w`, `w = (ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ u₀)) - a • (R *ᵥ (V *ᵥ w))`, and
`ν - firstOrderEigvals lam Φ a α = a * (Uinv α ⬝ᵥ (V *ᵥ w))`. -/
theorem eigenvalue_sub_firstOrderEigvals_split [Field 𝕜] {A₀ U Uinv V : Matrix n n 𝕜}
    {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α)
    (heig : (A₀ + a • V) *ᵥ u = ν • u) (hnorm : Uinv α ⬝ᵥ u = 1) :
    let Φ := firstOrderModalCoeff U Uinv V
    let R := simpleReducedResolvent U Uinv lam α
    let u₀ := U *ᵥ Pi.single α (1 : 𝕜)
    let w := (1 - simpleRankOneProj U Uinv α) *ᵥ u
    u = u₀ + w ∧
      w = (ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ u₀)) - a • (R *ᵥ (V *ᵥ w)) ∧
      ν - firstOrderEigvals lam Φ a α = a * (Uinv α ⬝ᵥ (V *ᵥ w)) := by
  dsimp only
  have hPu : simpleRankOneProj U Uinv α *ᵥ u = U *ᵥ Pi.single α (1 : 𝕜) := by
    rw [simpleRankOneProj_mulVec, hnorm, one_smul]
  have hsplit : u = U *ᵥ Pi.single α (1 : 𝕜) + (1 - simpleRankOneProj U Uinv α) *ᵥ u := by
    rw [sub_mulVec, one_mulVec, hPu]; abel
  have hRu : simpleReducedResolvent U Uinv lam α *ᵥ u =
      simpleReducedResolvent U Uinv lam α *ᵥ ((1 - simpleRankOneProj U Uinv α) *ᵥ u) := by
    conv_lhs => rw [hsplit]
    rw [mulVec_add, simpleReducedResolvent_mulVec_single hUinvU lam α, zero_add]
  have hshift : (A₀ - lam α • 1) *ᵥ u = (ν - lam α) • u - a • (V *ᵥ u) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_smul]
    rw [add_mulVec, smul_mulVec] at heig; rw [eq_sub_of_add_eq heig]; abel
  have hw : (1 - simpleRankOneProj U Uinv α) *ᵥ u =
      (ν - lam α) • (simpleReducedResolvent U Uinv lam α *ᵥ
          ((1 - simpleRankOneProj U Uinv α) *ᵥ u)) -
        a • (simpleReducedResolvent U Uinv lam α *ᵥ (V *ᵥ (U *ᵥ Pi.single α (1 : 𝕜)))) -
        a • (simpleReducedResolvent U Uinv lam α *ᵥ
          (V *ᵥ ((1 - simpleRankOneProj U Uinv α) *ᵥ u))) := by
    have hVsplit : V *ᵥ u =
        V *ᵥ (U *ᵥ Pi.single α (1 : 𝕜)) + V *ᵥ ((1 - simpleRankOneProj U Uinv α) *ᵥ u) := by
      conv_lhs => rw [hsplit]; rw [mulVec_add]
    calc (1 - simpleRankOneProj U Uinv α) *ᵥ u
        = (simpleReducedResolvent U Uinv lam α * (A₀ - lam α • 1)) *ᵥ u := by
          rw [simpleReducedResolvent_mul_sub hA₀ hUUinv hUinvU hsep]
      _ = (ν - lam α) • (simpleReducedResolvent U Uinv lam α *ᵥ u) -
            a • (simpleReducedResolvent U Uinv lam α *ᵥ (V *ᵥ u)) := by
          rw [← mulVec_mulVec, hshift, mulVec_sub, mulVec_smul, mulVec_smul]
      _ = _ := by rw [hRu, hVsplit, mulVec_add, smul_add]; abel
  have hleft : Uinv α ᵥ* A₀ = lam α • Uinv α := by
    rw [← row_eq_single_vecMul Uinv α, vecMul_vecMul, hA₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hUinvU, Matrix.one_mul, ← vecMul_vecMul]
    have hdiag : Pi.single α (1 : 𝕜) ᵥ* diagonal lam = lam α • Pi.single α (1 : 𝕜) := by
      ext i; rw [vecMul_diagonal]; by_cases hi : i = α <;> simp [hi]
    rw [hdiag, smul_vecMul]
  have hΦαα : Uinv α ⬝ᵥ (V *ᵥ (U *ᵥ Pi.single α (1 : 𝕜))) = firstOrderModalCoeff U Uinv V α α := by
    rw [← row_eq_single_vecMul Uinv α, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← firstOrderModalCoeff_def, col_eq_mulVec_single, dotProduct, Finset.sum_eq_single α]
    · simp [Pi.single_eq_same]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hν : ν - firstOrderEigvals lam (firstOrderModalCoeff U Uinv V) a α =
      a * (Uinv α ⬝ᵥ (V *ᵥ ((1 - simpleRankOneProj U Uinv α) *ᵥ u))) := by
    have hdot := congrArg (fun x ↦ Uinv α ⬝ᵥ x) heig
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_mulVec, hleft, smul_dotProduct, hnorm, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at hdot
    rw [firstOrderEigvals_apply, ← hdot]; conv_lhs => rw [hsplit]
    rw [mulVec_add, dotProduct_add, hΦαα]; ring
  exact ⟨hsplit, hw, hν⟩

/-- **Exact second-order eigenvalue perturbation identity**:
`ν - (lam α + a * Φ α α) = -a ^ 2 * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ (V *ᵥ u₀)))) +
 a * (ν - lam α) * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ w))) - a ^ 2 * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ (V *ᵥ w))))`. -/
theorem eigenvalue_sub_firstOrderEigvals_eq [Field 𝕜] {A₀ U Uinv V : Matrix n n 𝕜}
    {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α)
    (heig : (A₀ + a • V) *ᵥ u = ν • u) (hnorm : Uinv α ⬝ᵥ u = 1) :
    let Φ := firstOrderModalCoeff U Uinv V
    let R := simpleReducedResolvent U Uinv lam α
    let u₀ := U *ᵥ Pi.single α (1 : 𝕜)
    let w := (1 - simpleRankOneProj U Uinv α) *ᵥ u
    ν - firstOrderEigvals lam Φ a α =
      -(a ^ 2) * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ (V *ᵥ u₀)))) +
        a * (ν - lam α) * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ w))) -
        a ^ 2 * (Uinv α ⬝ᵥ (V *ᵥ (R *ᵥ (V *ᵥ w)))) := by
  dsimp only
  obtain ⟨_, hw, hν⟩ := eigenvalue_sub_firstOrderEigvals_split hA₀ hUUinv hUinvU hsep heig hnorm
  rw [hν]; conv_lhs => rw [hw]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring

end ReducedResolvent

/-! ### Asymptotics `O(a²)` and quantitative second-order perturbation bounds -/

section NormedAnalysis
open scoped Matrix.Norms.Operator NNReal
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- Dimension-free `L∞` operator-norm bound for `firstOrderModalSkew`:
when `0 < gap` and `gap ≤ ‖lam i - lam j‖` for all `i ≠ j`,
`‖firstOrderModalSkew lam Φ‖ ≤ gap⁻¹ * ‖Φ‖`. -/
theorem norm_firstOrderModalSkew_le [NormedField 𝕜] {lam : n → 𝕜} {gap : ℝ} (hgap : 0 < gap)
    (hsep : ∀ i j, i ≠ j → gap ≤ ‖lam i - lam j‖) (Φ : Matrix n n 𝕜) :
    ‖firstOrderModalSkew lam Φ‖ ≤ gap⁻¹ * ‖Φ‖ := by
  let g : ℝ≥0 := ⟨gap⁻¹, inv_nonneg.mpr hgap.le⟩
  rw [linfty_opNorm_def, linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset n).sup fun i ↦ ∑ j : n, ‖firstOrderModalSkew lam Φ i j‖₊) ≤
      g * ((Finset.univ : Finset n).sup fun i ↦ ∑ j : n, ‖Φ i j‖₊) := Finset.sup_le fun i _ ↦ by
    calc ∑ j : n, ‖firstOrderModalSkew lam Φ i j‖₊ ≤ ∑ j : n, g * ‖Φ i j‖₊ :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [firstOrderModalSkew_def, hadamard_apply, nnNorm_mul]
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            by_cases hij : i = j
            · subst hij; rw [cauchyGapMatrix_apply_diag, nnNorm_zero]; exact zero_le
            · rw [cauchyGapMatrix_apply_of_ne _ hij, ← NNReal.coe_le_coe]
              change ‖(lam i - lam j)⁻¹‖ ≤ gap⁻¹; rw [norm_inv]; exact inv_anti₀ hgap (hsep i j hij)
      _ = g * ∑ j : n, ‖Φ i j‖₊ := by rw [← Finset.mul_sum]
      _ ≤ g * ((Finset.univ : Finset n).sup fun i ↦ ∑ j : n, ‖Φ i j‖₊) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup (f := fun i ↦ ∑ j : n, ‖Φ i j‖₊) (Finset.mem_univ i)) zero_le
  exact_mod_cast hsup

/-- The `L∞` operator norm of `diagonal (diag Φ)` is at most `‖Φ‖`. -/
theorem norm_diagonal_diag_le [NormedRing 𝕜] (Φ : Matrix n n 𝕜) : ‖diagonal (diag Φ)‖ ≤ ‖Φ‖ := by
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg Φ)).mpr fun i ↦ norm_apply_le_linfty_opNorm Φ i i

/-- Explicit `L∞` operator-norm bound for `simpleReducedResolvent`:
when `0 < δ` and `δ ≤ ‖lam α - lam j‖` for all `j ≠ α`,
`‖simpleReducedResolvent U Uinv lam α‖ ≤ ‖U‖ * δ⁻¹ * ‖Uinv‖`. -/
theorem norm_simpleReducedResolvent_le [NormedField 𝕜] (U Uinv : Matrix n n 𝕜) {lam : n → 𝕜}
    {α : n} {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j, j ≠ α → δ ≤ ‖lam α - lam j‖) :
    ‖simpleReducedResolvent U Uinv lam α‖ ≤ ‖U‖ * δ⁻¹ * ‖Uinv‖ := by
  rw [simpleReducedResolvent_def]
  have hd : ‖diagonal (fun j ↦ if j = α then 0 else (lam j - lam α)⁻¹)‖ ≤ δ⁻¹ := by
    rw [linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).mpr fun j ↦ ?_
    by_cases hj : j = α
    · subst hj; simp [inv_nonneg.mpr hδ.le]
    · simp only [hj, ↓reduceIte, norm_inv]; rw [norm_sub_rev]; exact inv_anti₀ hδ (hsep j hj)
  exact (linfty_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _)

/-- Asymptotic `O(a²)` left-times-right biorthogonality residual at `𝓝 (0 : 𝕜)`. -/
theorem firstOrderLeftVecs_mul_firstOrderRightVecs_sub_one_isBigO_sq [NontriviallyNormedField 𝕜]
    {U Uinv : Matrix n n 𝕜} (hUinvU : Uinv * U = 1) (W : Matrix n n 𝕜) :
    (fun a : 𝕜 ↦ firstOrderLeftVecs Uinv W a * firstOrderRightVecs U W a - 1) =O[𝓝 (0 : 𝕜)]
      (fun a : 𝕜 ↦ a ^ 2) := by
  refine Asymptotics.IsBigO.of_bound ‖W * W‖ (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [firstOrderLeftVecs_mul_firstOrderRightVecs hUinvU W a, sub_sub_cancel_left, norm_neg,
    norm_smul, mul_comm]

/-- Asymptotic `O(a²)` right-times-left biorthogonality residual at `𝓝 (0 : 𝕜)`. -/
theorem firstOrderRightVecs_mul_firstOrderLeftVecs_sub_one_isBigO_sq [NontriviallyNormedField 𝕜]
    {U Uinv : Matrix n n 𝕜} (hUUinv : U * Uinv = 1) (W : Matrix n n 𝕜) :
    (fun a : 𝕜 ↦ firstOrderRightVecs U W a * firstOrderLeftVecs Uinv W a - 1) =O[𝓝 (0 : 𝕜)]
      (fun a : 𝕜 ↦ a ^ 2) := by
  refine Asymptotics.IsBigO.of_bound ‖U * W * W * Uinv‖ (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [firstOrderRightVecs_mul_firstOrderLeftVecs hUUinv W a, sub_sub_cancel_left, norm_neg,
    norm_smul, mul_comm]

/-- Asymptotic `O(a²)` full matrix approximation residual at `𝓝 (0 : 𝕜)`. -/
theorem firstOrderApproxMatrix_sub_isBigO_sq [NontriviallyNormedField 𝕜]
    {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) :
    let Φ := firstOrderModalCoeff U Uinv V; let W := firstOrderModalSkew lam Φ
    (fun a : 𝕜 ↦ firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a *
        firstOrderLeftVecs Uinv W a - (A₀ + a • V)) =O[𝓝 (0 : 𝕜)] (fun a : 𝕜 ↦ a ^ 2) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  set D := diagonal (diag Φ); set M₂ := U * (D * W - W * D - W * diagonal lam * W) * Uinv
  set M₃ := U * (W * D * W) * Uinv
  refine Asymptotics.IsBigO.of_bound (‖M₂‖ + ‖M₃‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one] with a ha
  rw [Metric.mem_ball, dist_zero_right] at ha; rw [firstOrderApproxMatrix_sub hA₀ hUUinv hsep a]
  have ha3 : ‖a ^ 3‖ = ‖a‖ * ‖a ^ 2‖ := by rw [show a ^ 3 = a * a ^ 2 by ring, norm_mul]
  calc ‖a ^ 2 • M₂ - a ^ 3 • M₃‖ ≤ ‖a ^ 2‖ * ‖M₂‖ + (‖a‖ * ‖a ^ 2‖) * ‖M₃‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, ha3])
    _ ≤ ‖a ^ 2‖ * ‖M₂‖ + (1 * ‖a ^ 2‖) * ‖M₃‖ := by gcongr
    _ = (‖M₂‖ + ‖M₃‖) * ‖a ^ 2‖ := by ring

/-- Asymptotic `O(a²)` right eigenpair residual at `𝓝 (0 : 𝕜)`. -/
theorem firstOrderRightEigenResidual_isBigO_sq [NontriviallyNormedField 𝕜]
    {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) :
    let Φ := firstOrderModalCoeff U Uinv V; let W := firstOrderModalSkew lam Φ
    (fun a : 𝕜 ↦ (A₀ + a • V) * firstOrderRightVecs U W a -
        firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a) =O[𝓝 (0 : 𝕜)]
      (fun a : 𝕜 ↦ a ^ 2) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  refine Asymptotics.IsBigO.of_bound ‖U * (W * diagonal (diag Φ) - Φ * W)‖
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [firstOrderRightEigenResidual_eq hA₀ hUUinv hUinvU hsep a, norm_smul, mul_comm]

/-- Asymptotic `O(a²)` left eigenpair residual at `𝓝 (0 : 𝕜)`. -/
theorem firstOrderLeftEigenResidual_isBigO_sq [NontriviallyNormedField 𝕜]
    {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ i j, i ≠ j → lam i ≠ lam j) :
    let Φ := firstOrderModalCoeff U Uinv V; let W := firstOrderModalSkew lam Φ
    (fun a : 𝕜 ↦ firstOrderLeftVecs Uinv W a * (A₀ + a • V) -
        firstOrderEigvalMatrix lam Φ a * firstOrderLeftVecs Uinv W a) =O[𝓝 (0 : 𝕜)]
      (fun a : 𝕜 ↦ a ^ 2) := by
  dsimp only
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  refine Asymptotics.IsBigO.of_bound ‖(W * Φ - diagonal (diag Φ) * W) * Uinv‖
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [firstOrderLeftEigenResidual_eq hA₀ hUUinv hUinvU hsep a, norm_smul, mul_comm]

private theorem norm_row_dotProduct_le [NormedField 𝕜] (M : Matrix n n 𝕜) (α : n) (x : n → 𝕜) :
    ‖M α ⬝ᵥ x‖ ≤ ‖M‖ * ‖x‖ :=
  (norm_le_pi_norm (M *ᵥ x) α).trans (linfty_opNorm_mulVec M x)

private theorem norm_mulVec_single_one_le [NormedField 𝕜] (M : Matrix n n 𝕜) (α : n) :
    ‖M *ᵥ Pi.single α (1 : 𝕜)‖ ≤ ‖M‖ := by
  have h1 : ‖(Pi.single α (1 : 𝕜) : n → 𝕜)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = α <;> simp [hj]
  exact (linfty_opNorm_mulVec M _).trans
    ((mul_le_mul_of_nonneg_left h1 (norm_nonneg M)).trans_eq (mul_one _))

/-- **Quantitative complementary eigenvector bound**: for `(A₀ + a • V) *ᵥ u = ν • u` with
`Uinv α ⬝ᵥ u = 1` and `‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖ ≤ θ < 1`,
`‖(1 - P_α) *ᵥ u‖ ≤ (1 - θ)⁻¹ * ‖R‖ * ‖V‖ * ‖U‖ * ‖a‖`. -/
theorem norm_eigenvector_compl_le [NormedField 𝕜] {A₀ U Uinv V : Matrix n n 𝕜}
    {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜} {θ : ℝ}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α)
    (heig : (A₀ + a • V) *ᵥ u = ν • u) (hnorm : Uinv α ⬝ᵥ u = 1)
    (hθ : θ < 1)
    (hsmall : ‖ν - lam α‖ * ‖simpleReducedResolvent U Uinv lam α‖ +
        ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤ θ) :
    ‖(1 - simpleRankOneProj U Uinv α) *ᵥ u‖ ≤
      (1 - θ)⁻¹ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ * ‖U‖ * ‖a‖ := by
  obtain ⟨_, hw, _⟩ := eigenvalue_sub_firstOrderEigvals_split hA₀ hUUinv hUinvU hsep heig hnorm
  set R := simpleReducedResolvent U Uinv lam α; set u₀ := U *ᵥ Pi.single α (1 : 𝕜)
  set w := (1 - simpleRankOneProj U Uinv α) *ᵥ u
  have h1 : ‖w‖ ≤ ‖ν - lam α‖ * ‖R‖ * ‖w‖ + ‖a‖ * ‖R‖ * ‖V‖ * ‖u₀‖ + ‖a‖ * ‖R‖ * ‖V‖ * ‖w‖ := by
    calc ‖w‖ = ‖(ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ u₀)) - a • (R *ᵥ (V *ᵥ w))‖ :=
          congrArg norm hw
      _ ≤ ‖(ν - lam α) • (R *ᵥ w)‖ + ‖a • (R *ᵥ (V *ᵥ u₀))‖ + ‖a • (R *ᵥ (V *ᵥ w))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖ν - lam α‖ * ‖R *ᵥ w‖ + ‖a‖ * ‖R *ᵥ (V *ᵥ u₀)‖ + ‖a‖ * ‖R *ᵥ (V *ᵥ w)‖ := by
          rw [norm_smul, norm_smul, norm_smul]
      _ ≤ ‖ν - lam α‖ * (‖R‖ * ‖w‖) + ‖a‖ * (‖R‖ * (‖V‖ * ‖u₀‖)) +
            ‖a‖ * (‖R‖ * (‖V‖ * ‖w‖)) := by
          gcongr
          · exact linfty_opNorm_mulVec R w
          · exact (linfty_opNorm_mulVec R _).trans
              (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec V u₀) (norm_nonneg R))
          · exact (linfty_opNorm_mulVec R _).trans
              (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec V w) (norm_nonneg R))
      _ = ‖ν - lam α‖ * ‖R‖ * ‖w‖ + ‖a‖ * ‖R‖ * ‖V‖ * ‖u₀‖ + ‖a‖ * ‖R‖ * ‖V‖ * ‖w‖ := by ring
  have h2 : (1 - θ) * ‖w‖ ≤ ‖a‖ * ‖R‖ * ‖V‖ * ‖U‖ := by
    have hu₀ : ‖u₀‖ ≤ ‖U‖ := norm_mulVec_single_one_le U α
    have hcoeff : (‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖) * ‖w‖ ≤ θ * ‖w‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)
    have h3 : ‖a‖ * ‖R‖ * ‖V‖ * ‖u₀‖ ≤ ‖a‖ * ‖R‖ * ‖V‖ * ‖U‖ := by gcongr
    nlinarith
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ
  calc ‖w‖ = (1 - θ)⁻¹ * ((1 - θ) * ‖w‖) := by rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (1 - θ)⁻¹ * (‖a‖ * ‖R‖ * ‖V‖ * ‖U‖) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    _ = (1 - θ)⁻¹ * ‖R‖ * ‖V‖ * ‖U‖ * ‖a‖ := by ring

/-- **Quantitative second-order eigenvalue perturbation error bound**:
`‖ν - firstOrderEigvals lam Φ a α‖ ≤ (1 - θ)⁻¹ * ‖Uinv‖ * ‖R‖ * ‖V‖ ^ 2 * ‖U‖ * ‖a‖ ^ 2`. -/
theorem norm_eigenvalue_sub_firstOrderEigvals_le [NormedField 𝕜] {A₀ U Uinv V : Matrix n n 𝕜}
    {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜} {θ : ℝ}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α) (heig : (A₀ + a • V) *ᵥ u = ν • u)
    (hnorm : Uinv α ⬝ᵥ u = 1) (hθ : θ < 1)
    (hsmall : ‖ν - lam α‖ * ‖simpleReducedResolvent U Uinv lam α‖ +
        ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤ θ) :
    ‖ν - firstOrderEigvals lam (firstOrderModalCoeff U Uinv V) a α‖ ≤
      (1 - θ)⁻¹ * ‖Uinv‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ^ 2 * ‖U‖ * ‖a‖ ^ 2 := by
  obtain ⟨_, _, hν⟩ := eigenvalue_sub_firstOrderEigvals_split hA₀ hUUinv hUinvU hsep heig hnorm
  have hw := norm_eigenvector_compl_le hA₀ hUUinv hUinvU hsep heig hnorm hθ hsmall
  calc ‖ν - firstOrderEigvals lam (firstOrderModalCoeff U Uinv V) a α‖
      = ‖a‖ * ‖Uinv α ⬝ᵥ (V *ᵥ ((1 - simpleRankOneProj U Uinv α) *ᵥ u))‖ := by rw [hν, norm_mul]
    _ ≤ ‖a‖ * (‖Uinv‖ * (‖V‖ * ‖(1 - simpleRankOneProj U Uinv α) *ᵥ u‖)) := by
        gcongr; exact (norm_row_dotProduct_le Uinv α _).trans
          (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec V _) (norm_nonneg _))
    _ ≤ ‖a‖ * (‖Uinv‖ * (‖V‖ *
          ((1 - θ)⁻¹ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ * ‖U‖ * ‖a‖))) := by gcongr
    _ = (1 - θ)⁻¹ * ‖Uinv‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ^ 2 * ‖U‖ * ‖a‖ ^ 2 := by
        ring

/-- **Spectral-gap form of the second-order eigenvalue error bound**: if `δ > 0` separates `lam α`
from all other `lam j`, and both `‖ν - lam α‖ * (‖U‖ * ‖Uinv‖) ≤ δ / 4` and
`‖a‖ * ‖V‖ * (‖U‖ * ‖Uinv‖) ≤ δ / 4`, then
`‖ν - firstOrderEigvals lam Φ a α‖ ≤ 2 * (‖U‖ * ‖Uinv‖) ^ 2 * ‖V‖ ^ 2 * δ⁻¹ * ‖a‖ ^ 2`. -/
theorem norm_eigenvalue_sub_firstOrderEigvals_le_of_gap [NormedField 𝕜]
    {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜} {δ : ℝ}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hδ : 0 < δ) (hgap : ∀ j, j ≠ α → δ ≤ ‖lam α - lam j‖)
    (heig : (A₀ + a • V) *ᵥ u = ν • u) (hnorm : Uinv α ⬝ᵥ u = 1)
    (hν_close : ‖ν - lam α‖ * (‖U‖ * ‖Uinv‖) ≤ δ / 4)
    (ha_small : ‖a‖ * ‖V‖ * (‖U‖ * ‖Uinv‖) ≤ δ / 4) :
    ‖ν - firstOrderEigvals lam (firstOrderModalCoeff U Uinv V) a α‖ ≤
      2 * (‖U‖ * ‖Uinv‖) ^ 2 * ‖V‖ ^ 2 * δ⁻¹ * ‖a‖ ^ 2 := by
  have hsep : ∀ j, j ≠ α → lam j ≠ lam α := fun j hj heq ↦ by
    have h := hgap j hj; rw [heq, sub_self, norm_zero] at h; linarith
  have hR := norm_simpleReducedResolvent_le U Uinv hδ hgap
  have hsmall : ‖ν - lam α‖ * ‖simpleReducedResolvent U Uinv lam α‖ +
      ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤ 1 / 2 := by
    have h1 : ‖ν - lam α‖ * ‖simpleReducedResolvent U Uinv lam α‖ ≤ 1 / 4 :=
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hν_close (inv_nonneg.mpr hδ.le)).trans_eq (by field_simp))
    have h2 : ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤ 1 / 4 :=
      ((show ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤
          ‖a‖ * (‖U‖ * δ⁻¹ * ‖Uinv‖) * ‖V‖ by gcongr).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right ha_small (inv_nonneg.mpr hδ.le)).trans_eq (by field_simp))
    linarith
  have hmain := norm_eigenvalue_sub_firstOrderEigvals_le hA₀ hUUinv hUinvU hsep heig hnorm
    (by norm_num : (1 / 2 : ℝ) < 1) hsmall
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hmain
  exact hmain.trans ((show _ ≤ 2 * ‖Uinv‖ * (‖U‖ * δ⁻¹ * ‖Uinv‖) * ‖V‖ ^ 2 * ‖U‖ * ‖a‖ ^ 2 by
    gcongr).trans_eq (by ring))

/-- **Quantitative second-order eigenvector approximation error**: the exact eigenvector `u`
deviates from column `α` of `firstOrderRightVecs U W a` by at most
`(‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖) * ((1 - θ)⁻¹ * ‖R‖ * ‖V‖ * ‖U‖ * ‖a‖)`. -/
theorem norm_eigenvector_sub_firstOrderRightVecs_le [NormedField 𝕜]
    {A₀ U Uinv V : Matrix n n 𝕜} {lam : n → 𝕜} {α : n} {a ν : 𝕜} {u : n → 𝕜} {θ : ℝ}
    (hA₀ : A₀ = U * diagonal lam * Uinv) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hsep : ∀ j, j ≠ α → lam j ≠ lam α) (heig : (A₀ + a • V) *ᵥ u = ν • u)
    (hnorm : Uinv α ⬝ᵥ u = 1) (hθ : θ < 1)
    (hsmall : ‖ν - lam α‖ * ‖simpleReducedResolvent U Uinv lam α‖ +
        ‖a‖ * ‖simpleReducedResolvent U Uinv lam α‖ * ‖V‖ ≤ θ) :
    let Φ := firstOrderModalCoeff U Uinv V
    let W := firstOrderModalSkew lam Φ
    let R := simpleReducedResolvent U Uinv lam α
    ‖u - firstOrderRightVecs U W a *ᵥ Pi.single α (1 : 𝕜)‖ ≤
      (‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖) * ((1 - θ)⁻¹ * ‖R‖ * ‖V‖ * ‖U‖ * ‖a‖) := by
  dsimp only
  obtain ⟨hsplit, hw, _⟩ := eigenvalue_sub_firstOrderEigvals_split hA₀ hUUinv hUinvU hsep heig hnorm
  have hcol := firstOrderRightVecs_mulVec_single U Uinv V lam a α; dsimp only at hcol
  set R := simpleReducedResolvent U Uinv lam α; set w := (1 - simpleRankOneProj U Uinv α) *ᵥ u
  have hdiff : u - firstOrderRightVecs U (firstOrderModalSkew lam (firstOrderModalCoeff U Uinv V))
      a *ᵥ Pi.single α (1 : 𝕜) = (ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ w)) := by
    rw [hcol]; conv_lhs => rw [hsplit]
    calc _ = w + a • (R *ᵥ (V *ᵥ (U *ᵥ Pi.single α (1 : 𝕜)))) := by abel
      _ = (ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ w)) := by
          conv_lhs => rw [show w = (ν - lam α) • (R *ᵥ w) -
            a • (R *ᵥ (V *ᵥ (U *ᵥ Pi.single α (1 : 𝕜)))) - a • (R *ᵥ (V *ᵥ w)) from hw]
          abel
  have hw_le := norm_eigenvector_compl_le hA₀ hUUinv hUinvU hsep heig hnorm hθ hsmall
  calc _ = ‖(ν - lam α) • (R *ᵥ w) - a • (R *ᵥ (V *ᵥ w))‖ := by rw [hdiff]
    _ ≤ ‖ν - lam α‖ * (‖R‖ * ‖w‖) + ‖a‖ * (‖R‖ * (‖V‖ * ‖w‖)) := by
        refine ((norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul])).trans ?_
        gcongr
        · exact linfty_opNorm_mulVec R w
        · exact (linfty_opNorm_mulVec R _).trans
            (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec V w) (norm_nonneg R))
    _ = (‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖) * ‖w‖ := by ring
    _ ≤ (‖ν - lam α‖ * ‖R‖ + ‖a‖ * ‖R‖ * ‖V‖) * ((1 - θ)⁻¹ * ‖R‖ * ‖V‖ * ‖U‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)

end NormedAnalysis

/-! ### Multi-step Bamieh Euler homotopy continuation -/

section Homotopy
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- One step of Bamieh's first-order Euler homotopy continuation for perturbation `V` and step
size `a`. -/
def bamiehStep [Field 𝕜] (U : Matrix n n 𝕜) (lam : n → 𝕜) (Uinv V : Matrix n n 𝕜) (a : 𝕜) :
    Matrix n n 𝕜 × (n → 𝕜) × Matrix n n 𝕜 :=
  let Φ := firstOrderModalCoeff U Uinv V; let W := firstOrderModalSkew lam Φ
  (firstOrderRightVecs U W a, firstOrderEigvals lam Φ a, firstOrderLeftVecs Uinv W a)

/-- Definitional expansion of `Matrix.bamiehStep`. -/
theorem bamiehStep_def [Field 𝕜] (U : Matrix n n 𝕜) (lam : n → 𝕜) (Uinv V : Matrix n n 𝕜) (a : 𝕜) :
    bamiehStep U lam Uinv V a =
      (firstOrderRightVecs U (firstOrderModalSkew lam (firstOrderModalCoeff U Uinv V)) a,
        firstOrderEigvals lam (firstOrderModalCoeff U Uinv V) a,
        firstOrderLeftVecs Uinv (firstOrderModalSkew lam (firstOrderModalCoeff U Uinv V)) a) := by
  rfl

/-- Iterated `k`-step Bamieh Euler homotopy continuation starting from `(U₀, lam₀, Uinv₀)` with
perturbation `V` and constant step size `a`. -/
def bamiehIter [Field 𝕜] (U₀ : Matrix n n 𝕜) (lam₀ : n → 𝕜) (Uinv₀ V : Matrix n n 𝕜) (a : 𝕜) :
    ℕ → Matrix n n 𝕜 × (n → 𝕜) × Matrix n n 𝕜
  | 0 => (U₀, lam₀, Uinv₀)
  | k + 1 => let s := bamiehIter U₀ lam₀ Uinv₀ V a k; bamiehStep s.1 s.2.1 s.2.2 V a

/-- Zero-step base case of `Matrix.bamiehIter`. -/
@[simp, grind =] theorem bamiehIter_zero [Field 𝕜] (U₀ : Matrix n n 𝕜) (lam₀ : n → 𝕜)
    (Uinv₀ V : Matrix n n 𝕜) (a : 𝕜) :
    bamiehIter U₀ lam₀ Uinv₀ V a 0 = (U₀, lam₀, Uinv₀) := by rfl

/-- Recursive step of `Matrix.bamiehIter`. -/
@[simp, grind =] theorem bamiehIter_succ [Field 𝕜] (U₀ : Matrix n n 𝕜) (lam₀ : n → 𝕜)
    (Uinv₀ V : Matrix n n 𝕜) (a : 𝕜) (k : ℕ) :
    bamiehIter U₀ lam₀ Uinv₀ V a (k + 1) =
      let s := bamiehIter U₀ lam₀ Uinv₀ V a k; bamiehStep s.1 s.2.1 s.2.2 V a := by rfl

private theorem rightEigenResidual_eq_of_approx [CommRing 𝕜] (A U Uinv : Matrix n n 𝕜)
    (lam : n → 𝕜) : A * U - U * diagonal lam =
      U * diagonal lam * (Uinv * U - 1) - (U * diagonal lam * Uinv - A) * U := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel

private theorem leftEigenResidual_eq_of_approx [CommRing 𝕜] (A U Uinv : Matrix n n 𝕜)
    (lam : n → 𝕜) : Uinv * A - diagonal lam * Uinv =
      (Uinv * U - 1) * diagonal lam * Uinv - Uinv * (U * diagonal lam * Uinv - A) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel

section Convergence
open scoped Matrix.Norms.Operator

private theorem real_affine_recurrence_le {m : ℕ} {r c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c)
    {e : ℕ → ℝ} (h0 : e 0 ≤ 0) (hstep : ∀ k, k < m → e (k + 1) ≤ r * e k + c) :
    ∀ k ≤ m, e k ≤ (k : ℝ) * r ^ k * c := by
  intro k hk; induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    have hr_nn : 0 ≤ r := zero_le_one.trans hr; have hr_pow : 1 ≤ r ^ (k + 1) := one_le_pow₀ hr
    calc e (k + 1) ≤ r * ((k : ℝ) * r ^ k * c) + c :=
          (hstep k hkm).trans (by gcongr; exact ih (Nat.le_of_lt hkm))
      _ = (k : ℝ) * r ^ (k + 1) * c + 1 * c := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * r ^ (k + 1) * c + r ^ (k + 1) * c := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) * c := by push_cast; ring

private theorem norm_mul_three_le [NormedRing 𝕜] (A B C : Matrix n n 𝕜) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))

private theorem norm_modalCoeff_and_skew_le [NormedField 𝕜] {U Uinv : Matrix n n 𝕜}
    (V : Matrix n n 𝕜) {lam : n → 𝕜} {B_U B_Uinv gap : ℝ} (hgap : 0 < gap)
    (hU : ‖U‖ ≤ B_U) (hUinv : ‖Uinv‖ ≤ B_Uinv) (hsep : ∀ i j, i ≠ j → gap ≤ ‖lam i - lam j‖) :
    ‖firstOrderModalCoeff U Uinv V‖ ≤ B_Uinv * ‖V‖ * B_U ∧
      ‖firstOrderModalSkew lam (firstOrderModalCoeff U Uinv V)‖ ≤
        gap⁻¹ * (B_Uinv * ‖V‖ * B_U) := by
  have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans hUinv
  have hΦ : ‖firstOrderModalCoeff U Uinv V‖ ≤ B_Uinv * ‖V‖ * B_U := by
    rw [firstOrderModalCoeff_def]; exact (norm_mul_three_le Uinv V U).trans (by gcongr)
  exact ⟨hΦ, (norm_firstOrderModalSkew_le hgap hsep _).trans
    (mul_le_mul_of_nonneg_left hΦ (inv_nonneg.mpr hgap.le))⟩

/-- **Global right-times-left biorthogonality bound along `bamiehIter`**:
`‖U_k * Uinv_k - 1‖ ≤ k * (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2` for all `k ≤ m`. -/
theorem bamiehIter_rightMulLeft_bound [NormedField 𝕜]
    {U₀ Uinv₀ V : Matrix n n 𝕜} {lam₀ : n → 𝕜} {a : 𝕜} {m : ℕ}
    {B_U B_Uinv gap : ℝ}
    (hUUinv₀ : U₀ * Uinv₀ = 1) (hgap : 0 < gap)
    (hBU : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).1‖ ≤ B_U)
    (hBUinv : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.2‖ ≤ B_Uinv)
    (hsep : ∀ k < m, ∀ i j, i ≠ j →
      gap ≤ ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 i - (bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 j‖) :
    let C_W := gap⁻¹ * (B_Uinv * ‖V‖ * B_U)
    ∀ k ≤ m,
      ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).1 * (bamiehIter U₀ lam₀ Uinv₀ V a k).2.2 - 1‖ ≤
        (k : ℝ) * (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2 := by
  dsimp only
  set s := bamiehIter U₀ lam₀ Uinv₀ V a; set C_W := gap⁻¹ * (B_Uinv * ‖V‖ * B_U)
  intro k hk
  induction k with
  | zero => simp [s, hUUinv₀]
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    have hBU_nn : 0 ≤ B_U := (norm_nonneg _).trans (hBU k hkm)
    have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans (hBUinv k hkm)
    have hCW_nn : 0 ≤ C_W := by positivity
    have hW_le := (norm_modalCoeff_and_skew_le V hgap (hBU k hkm) (hBUinv k hkm) (hsep k hkm)).2
    set Wk := firstOrderModalSkew (s k).2.1 (firstOrderModalCoeff (s k).1 (s k).2.2 V)
    have hstep : (s (k + 1)).1 * (s (k + 1)).2.2 - 1 =
        ((s k).1 * (s k).2.2 - 1) - a ^ 2 • ((s k).1 * Wk * Wk * (s k).2.2) := by
      change firstOrderRightVecs (s k).1 Wk a * firstOrderLeftVecs (s k).2.2 Wk a - 1 = _
      rw [firstOrderRightVecs_mul_firstOrderLeftVecs_eq]; abel
    have hmul : ‖(s k).1 * Wk * Wk * (s k).2.2‖ ≤ B_U * B_Uinv * C_W ^ 2 := by
      have h1 := (linfty_opNorm_mul ((s k).1 * Wk * Wk) (s k).2.2).trans
        (mul_le_mul_of_nonneg_right (norm_mul_three_le (s k).1 Wk Wk) (norm_nonneg _))
      have := hBU k hkm; have := hBUinv k hkm
      calc ‖(s k).1 * Wk * Wk * (s k).2.2‖ ≤ ‖(s k).1‖ * ‖Wk‖ * ‖Wk‖ * ‖(s k).2.2‖ := h1
        _ ≤ B_U * C_W * C_W * B_Uinv := by gcongr
        _ = B_U * B_Uinv * C_W ^ 2 := by ring
    calc ‖(s (k + 1)).1 * (s (k + 1)).2.2 - 1‖
        ≤ ‖(s k).1 * (s k).2.2 - 1‖ + ‖a ^ 2 • ((s k).1 * Wk * Wk * (s k).2.2)‖ := by
          rw [hstep]; exact norm_sub_le _ _
      _ ≤ (k : ℝ) * (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2 + (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2 := by
          refine add_le_add (ih (Nat.le_of_lt hkm)) ?_
          rw [norm_smul, norm_pow, mul_comm (‖a‖ ^ 2)]
          exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2 := by push_cast; ring

/-- **Global `O(m⁻¹)` left-times-right biorthogonality bound along `bamiehIter`**:
`‖Uinv_k * U_k - 1‖ ≤ (C_W ^ 2 * Real.exp (2 * C_W)) / (m : ℝ)` for every `k ≤ m`. -/
theorem bamiehIter_biorthog_bound [NormedField 𝕜]
    {U₀ Uinv₀ V : Matrix n n 𝕜} {lam₀ : n → 𝕜} {a : 𝕜} {m : ℕ}
    {B_U B_Uinv gap : ℝ}
    (hm : 0 < m) (ha : ‖a‖ ≤ (m : ℝ)⁻¹)
    (hUinvU₀ : Uinv₀ * U₀ = 1) (hgap : 0 < gap)
    (hBU : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).1‖ ≤ B_U)
    (hBUinv : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.2‖ ≤ B_Uinv)
    (hsep : ∀ k < m, ∀ i j, i ≠ j →
      gap ≤ ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 i - (bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 j‖) :
    let C_W := gap⁻¹ * (B_Uinv * ‖V‖ * B_U)
    ∀ k ≤ m,
      ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.2 * (bamiehIter U₀ lam₀ Uinv₀ V a k).1 - 1‖ ≤
        (C_W ^ 2 * Real.exp (2 * C_W)) / (m : ℝ) := by
  dsimp only
  set s := bamiehIter U₀ lam₀ Uinv₀ V a; set C_W := gap⁻¹ * (B_Uinv * ‖V‖ * B_U)
  have hBU_nn : 0 ≤ B_U := (norm_nonneg _).trans (hBU 0 hm)
  have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans (hBUinv 0 hm)
  have hCW_nn : 0 ≤ C_W := by positivity
  set r := (1 + ‖a‖ * C_W) ^ 2; set c := ‖a‖ ^ 2 * C_W ^ 2
  have hr : 1 ≤ r := by
    have : 1 ≤ 1 + ‖a‖ * C_W := le_add_of_nonneg_right (mul_nonneg (norm_nonneg a) hCW_nn)
    nlinarith
  have hrec : ∀ k ≤ m, ‖(s k).2.2 * (s k).1 - 1‖ ≤ (k : ℝ) * r ^ k * c := by
    refine real_affine_recurrence_le hr (by positivity) (by simp [s, hUinvU₀]) fun k hkm ↦ ?_
    have hW_le := (norm_modalCoeff_and_skew_le V hgap (hBU k hkm) (hBUinv k hkm) (hsep k hkm)).2
    set Wk := firstOrderModalSkew (s k).2.1 (firstOrderModalCoeff (s k).1 (s k).2.2 V)
    set Ek := (s k).2.2 * (s k).1 - 1
    have hstep : (s (k + 1)).2.2 * (s (k + 1)).1 - 1 =
        (1 + a • Wk) * Ek * (1 - a • Wk) - a ^ 2 • (Wk * Wk) :=
      firstOrderLeftVecs_mul_firstOrderRightVecs_sub_one_eq (s k).1 (s k).2.2 Wk a
    have hexp : (1 + a • Wk) * Ek * (1 - a • Wk) =
        Ek + a • (Wk * Ek) - a • (Ek * Wk) - a ^ 2 • (Wk * Ek * Wk) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ← sq, Matrix.mul_assoc]; abel
    have h1 : ‖(1 + a • Wk) * Ek * (1 - a • Wk)‖ ≤ r * ‖Ek‖ := by
      rw [hexp]
      calc ‖Ek + a • (Wk * Ek) - a • (Ek * Wk) - a ^ 2 • (Wk * Ek * Wk)‖
          ≤ ‖Ek + a • (Wk * Ek) - a • (Ek * Wk)‖ + ‖a ^ 2 • (Wk * Ek * Wk)‖ := norm_sub_le _ _
        _ ≤ ‖Ek + a • (Wk * Ek)‖ + ‖a • (Ek * Wk)‖ + ‖a ^ 2 • (Wk * Ek * Wk)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖Ek‖ + ‖a • (Wk * Ek)‖ + ‖a • (Ek * Wk)‖ + ‖a ^ 2 • (Wk * Ek * Wk)‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖Ek‖ + ‖a‖ * ‖Wk * Ek‖ + ‖a‖ * ‖Ek * Wk‖ + ‖a‖ ^ 2 * ‖Wk * Ek * Wk‖ := by
            rw [norm_smul, norm_smul, norm_smul, norm_pow]
        _ ≤ ‖Ek‖ + ‖a‖ * (C_W * ‖Ek‖) + ‖a‖ * (‖Ek‖ * C_W) + ‖a‖ ^ 2 * (C_W * ‖Ek‖ * C_W) := by
            gcongr
            · exact (linfty_opNorm_mul Wk Ek).trans
                (mul_le_mul_of_nonneg_right hW_le (norm_nonneg _))
            · exact (linfty_opNorm_mul Ek Wk).trans
                (mul_le_mul_of_nonneg_left hW_le (norm_nonneg _))
            · exact (norm_mul_three_le Wk Ek Wk).trans (by gcongr)
        _ = r * ‖Ek‖ := by simp only [r]; ring
    have h2 : ‖a ^ 2 • (Wk * Wk)‖ ≤ c := by
      rw [norm_smul, norm_pow]
      calc ‖a‖ ^ 2 * ‖Wk * Wk‖ ≤ ‖a‖ ^ 2 * (C_W * C_W) :=
            mul_le_mul_of_nonneg_left ((linfty_opNorm_mul Wk Wk).trans (by gcongr)) (sq_nonneg _)
        _ = c := by simp only [c]; ring
    rw [hstep]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  intro k hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hk_le : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
  have hr_exp : r ^ k ≤ Real.exp (2 * C_W) := by
    calc r ^ k = (1 + ‖a‖ * C_W) ^ (2 * k) := by rw [pow_mul]
      _ ≤ (Real.exp (‖a‖ * C_W)) ^ (2 * k) := pow_le_pow_left₀ (by positivity)
            (by simpa [add_comm] using Real.add_one_le_exp (‖a‖ * C_W)) (2 * k)
      _ = Real.exp ((2 * k : ℕ) * (‖a‖ * C_W)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * C_W) := Real.exp_le_exp.mpr <| by
          push_cast; calc 2 * (k : ℝ) * (‖a‖ * C_W) ≤ 2 * (m : ℝ) * ((m : ℝ)⁻¹ * C_W) := by gcongr
            _ = 2 * C_W := by field_simp
  have hka : (k : ℝ) * ‖a‖ ^ 2 ≤ (m : ℝ)⁻¹ := by
    calc (k : ℝ) * ‖a‖ ^ 2 ≤ (m : ℝ) * ((m : ℝ)⁻¹) ^ 2 := by gcongr
      _ = (m : ℝ)⁻¹ := by field_simp
  calc ‖(s k).2.2 * (s k).1 - 1‖
      ≤ ((k : ℝ) * ‖a‖ ^ 2) * (C_W ^ 2 * r ^ k) := (hrec k hk).trans_eq (by ring)
    _ ≤ (m : ℝ)⁻¹ * (C_W ^ 2 * Real.exp (2 * C_W)) := by gcongr
    _ = (C_W ^ 2 * Real.exp (2 * C_W)) / (m : ℝ) := by rw [div_eq_inv_mul]

/-- **Global `O(m⁻¹)` matrix approximation bound along `bamiehIter`**:
`‖U_k * diagonal lam_k * Uinv_k - (A₀ + (k • a) • V)‖ ≤ k * (K_R / m²)` for all `k ≤ m`. -/
theorem bamiehIter_approx_bound [NormedField 𝕜]
    {A₀ U₀ Uinv₀ V : Matrix n n 𝕜} {lam₀ : n → 𝕜} {a : 𝕜} {m : ℕ}
    {B_U B_Uinv B_lam gap : ℝ}
    (hm : 0 < m) (ha : ‖a‖ ≤ (m : ℝ)⁻¹)
    (hA₀ : A₀ = U₀ * diagonal lam₀ * Uinv₀) (hUUinv₀ : U₀ * Uinv₀ = 1) (hgap : 0 < gap)
    (hBU : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).1‖ ≤ B_U)
    (hBUinv : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.2‖ ≤ B_Uinv)
    (hBlam : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.1‖ ≤ B_lam)
    (hsep : ∀ k < m, ∀ i j, i ≠ j →
      gap ≤ ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 i - (bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 j‖) :
    let C_Φ := B_Uinv * ‖V‖ * B_U
    let C_W := gap⁻¹ * C_Φ
    let K_R := (1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * C_W ^ 2) +
      B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)
    ∀ k ≤ m,
      ‖(bamiehIter U₀ lam₀ Uinv₀ V a k).1 * diagonal (bamiehIter U₀ lam₀ Uinv₀ V a k).2.1 *
          (bamiehIter U₀ lam₀ Uinv₀ V a k).2.2 - (A₀ + (k • a) • V)‖ ≤
        (k : ℝ) * (K_R / (m : ℝ) ^ 2) := by
  dsimp only
  set s := bamiehIter U₀ lam₀ Uinv₀ V a
  set C_Φ := B_Uinv * ‖V‖ * B_U; set C_W := gap⁻¹ * C_Φ
  set K_R := (1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * C_W ^ 2) +
    B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_le1 : ‖a‖ ≤ 1 := ha.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hE'_all := bamiehIter_rightMulLeft_bound hUUinv₀ hgap hBU hBUinv hsep
  intro k hk
  induction k with
  | zero => simp [s, hA₀]
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    have hBU_nn : 0 ≤ B_U := (norm_nonneg _).trans (hBU k hkm)
    have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans (hBUinv k hkm)
    have hBlam_nn : 0 ≤ B_lam := (norm_nonneg _).trans (hBlam k hkm)
    have hCΦ_nn : 0 ≤ C_Φ := by positivity
    have hCW_nn : 0 ≤ C_W := by positivity
    have hsep_ne : ∀ i j, i ≠ j → (s k).2.1 i ≠ (s k).2.1 j := fun i j hij heq ↦ by
      have h := hsep k hkm i j hij; rw [heq, sub_self, norm_zero] at h; linarith
    obtain ⟨hΦ_le, hW_le⟩ :=
      norm_modalCoeff_and_skew_le V hgap (hBU k hkm) (hBUinv k hkm) (hsep k hkm)
    set Uk := (s k).1; set lamk := (s k).2.1; set Uinvk := (s k).2.2
    set Φk := firstOrderModalCoeff Uk Uinvk V; set Wk := firstOrderModalSkew lamk Φk
    set Dk := diagonal (diag Φk); set E'k := Uk * Uinvk - 1
    have hD_le : ‖Dk‖ ≤ C_Φ := (norm_diagonal_diag_le Φk).trans hΦ_le
    have hΛ_le : ‖diagonal lamk‖ ≤ B_lam := by rw [linfty_opNorm_diagonal]; exact hBlam k hkm
    have hE'k_le : ‖E'k‖ ≤ (B_U * B_Uinv * C_W ^ 2) / (m : ℝ) := by
      have hk_le : (k : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt hkm)
      calc ‖E'k‖ ≤ (k : ℝ) * (B_U * B_Uinv * C_W ^ 2) * ‖a‖ ^ 2 := hE'_all k (Nat.le_of_lt hkm)
        _ ≤ (m : ℝ) * (B_U * B_Uinv * C_W ^ 2) * ((m : ℝ)⁻¹) ^ 2 := by gcongr
        _ = (B_U * B_Uinv * C_W ^ 2) / (m : ℝ) := by field_simp
    have hstep_id :
        (s (k + 1)).1 * diagonal (s (k + 1)).2.1 * (s (k + 1)).2.2 - (A₀ + ((k + 1) • a) • V) =
          (Uk * diagonal lamk * Uinvk - (A₀ + (k • a) • V)) +
          (a • (E'k * V + Uk * Uinvk * V * E'k) +
            (a ^ 2 • (Uk * (Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk) * Uinvk) -
              a ^ 3 • (Uk * (Wk * Dk * Wk) * Uinvk))) := by
      have hgen := firstOrderApproxMatrix_sub_general Uk Uinvk V hsep_ne a; dsimp only at hgen
      change firstOrderRightVecs Uk Wk a * firstOrderEigvalMatrix lamk Φk a *
          firstOrderLeftVecs Uinvk Wk a - (A₀ + ((k + 1) • a) • V) = _
      rw [succ_nsmul, add_smul, ← add_sub_assoc]
      calc _ = (Uk * diagonal lamk * Uinvk - (A₀ + (k • a) • V)) +
            (firstOrderRightVecs Uk Wk a * firstOrderEigvalMatrix lamk Φk a *
              firstOrderLeftVecs Uinvk Wk a - (Uk * diagonal lamk * Uinvk + a • V)) := by abel
        _ = _ := by rw [hgen]
    have hUk := hBU k hkm; have hUinvk := hBUinv k hkm
    have hterm1 : ‖a • (E'k * V + Uk * Uinvk * V * E'k)‖ ≤
        ((1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * C_W ^ 2)) / (m : ℝ) ^ 2 := by
      have hsum : ‖E'k * V + Uk * Uinvk * V * E'k‖ ≤ (1 + B_U * B_Uinv) * ‖V‖ * ‖E'k‖ := by
        calc _ ≤ ‖E'k‖ * ‖V‖ + ‖Uk‖ * ‖Uinvk‖ * ‖V‖ * ‖E'k‖ :=
              (norm_add_le _ _).trans (add_le_add (linfty_opNorm_mul _ _)
                ((linfty_opNorm_mul _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_three_le Uk Uinvk V) (norm_nonneg _))))
          _ ≤ ‖E'k‖ * ‖V‖ + B_U * B_Uinv * ‖V‖ * ‖E'k‖ := by gcongr
          _ = (1 + B_U * B_Uinv) * ‖V‖ * ‖E'k‖ := by ring
      rw [norm_smul]
      calc ‖a‖ * ‖E'k * V + Uk * Uinvk * V * E'k‖
          ≤ (m : ℝ)⁻¹ * ((1 + B_U * B_Uinv) * ‖V‖ * ((B_U * B_Uinv * C_W ^ 2) / (m : ℝ))) :=
            mul_le_mul ha (hsum.trans (mul_le_mul_of_nonneg_left hE'k_le (by positivity)))
              (norm_nonneg _) (inv_nonneg.mpr hm_pos.le)
        _ = ((1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * C_W ^ 2)) / (m : ℝ) ^ 2 := by field_simp
    have hterm2 :
        ‖a ^ 2 • (Uk * (Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk) * Uinvk) -
            a ^ 3 • (Uk * (Wk * Dk * Wk) * Uinvk)‖ ≤
          (B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)) / (m : ℝ) ^ 2 := by
      have hmid1 : ‖Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk‖ ≤
          2 * C_Φ * C_W + B_lam * C_W ^ 2 := by
        calc _ ≤ ‖Dk‖ * ‖Wk‖ + ‖Wk‖ * ‖Dk‖ + ‖Wk‖ * ‖diagonal lamk‖ * ‖Wk‖ :=
              (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)))
                (norm_mul_three_le _ _ _))
          _ ≤ C_Φ * C_W + C_W * C_Φ + C_W * B_lam * C_W := by gcongr
          _ = 2 * C_Φ * C_W + B_lam * C_W ^ 2 := by ring
      have hmid2 : ‖Wk * Dk * Wk‖ ≤ C_Φ * C_W ^ 2 := (norm_mul_three_le Wk Dk Wk).trans (by
        calc _ ≤ C_W * C_Φ * C_W := by gcongr
          _ = C_Φ * C_W ^ 2 := by ring)
      have hM1 : ‖Uk * (Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk) * Uinvk‖ ≤
          B_U * B_Uinv * (2 * C_Φ * C_W + B_lam * C_W ^ 2) := (norm_mul_three_le _ _ _).trans (by
        calc _ ≤ B_U * (2 * C_Φ * C_W + B_lam * C_W ^ 2) * B_Uinv := by gcongr
          _ = B_U * B_Uinv * (2 * C_Φ * C_W + B_lam * C_W ^ 2) := by ring)
      have hM2 : ‖Uk * (Wk * Dk * Wk) * Uinvk‖ ≤ B_U * B_Uinv * (C_Φ * C_W ^ 2) :=
        (norm_mul_three_le _ _ _).trans (by
          calc _ ≤ B_U * (C_Φ * C_W ^ 2) * B_Uinv := by gcongr
            _ = B_U * B_Uinv * (C_Φ * C_W ^ 2) := by ring)
      have ha3 : ‖a‖ ^ 3 ≤ ‖a‖ ^ 2 := by
        rw [pow_succ]; exact (mul_le_mul_of_nonneg_left ha_le1 (sq_nonneg _)).trans_eq (mul_one _)
      calc _ ≤ ‖a‖ ^ 2 * ‖Uk * (Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk) * Uinvk‖ +
              ‖a‖ ^ 3 * ‖Uk * (Wk * Dk * Wk) * Uinvk‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, norm_pow, norm_pow])
        _ ≤ ‖a‖ ^ 2 * (B_U * B_Uinv * (2 * C_Φ * C_W + B_lam * C_W ^ 2)) +
              ‖a‖ ^ 2 * (B_U * B_Uinv * (C_Φ * C_W ^ 2)) := by gcongr
        _ = ‖a‖ ^ 2 * (B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)) := by ring
        _ ≤ ((m : ℝ)⁻¹) ^ 2 * (B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)) := by
            gcongr
        _ = (B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)) / (m : ℝ) ^ 2 := by
            field_simp
    have hprev := ih (Nat.le_of_lt hkm)
    calc ‖(s (k + 1)).1 * diagonal (s (k + 1)).2.1 * (s (k + 1)).2.2 - (A₀ + ((k + 1) • a) • V)‖
        ≤ ‖Uk * diagonal lamk * Uinvk - (A₀ + (k • a) • V)‖ +
            (‖a • (E'k * V + Uk * Uinvk * V * E'k)‖ +
              ‖a ^ 2 • (Uk * (Dk * Wk - Wk * Dk - Wk * diagonal lamk * Wk) * Uinvk) -
                a ^ 3 • (Uk * (Wk * Dk * Wk) * Uinvk)‖) := by
          rw [hstep_id]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ (k : ℝ) * (K_R / (m : ℝ) ^ 2) + K_R / (m : ℝ) ^ 2 := by
          have : ((1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * C_W ^ 2)) / (m : ℝ) ^ 2 +
              (B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)) / (m : ℝ) ^ 2 =
              K_R / (m : ℝ) ^ 2 := by simp only [K_R]; ring
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * (K_R / (m : ℝ) ^ 2) := by push_cast; ring

private theorem bamiehStep_norm_bounds [NormedField 𝕜] {U Uinv V : Matrix n n 𝕜}
    {lam : n → 𝕜} {a : 𝕜} {B_U B_Uinv B_lam gap : ℝ}
    (ha1 : ‖a‖ ≤ 1) (hgap : 0 < gap) (hU : ‖U‖ ≤ B_U) (hUinv : ‖Uinv‖ ≤ B_Uinv)
    (hlam : ‖lam‖ ≤ B_lam) (hsep : ∀ i j, i ≠ j → gap ≤ ‖lam i - lam j‖) :
    let s := bamiehStep U lam Uinv V a
    let C_Φ := B_Uinv * ‖V‖ * B_U
    let C_W := gap⁻¹ * C_Φ
    ‖s.1‖ ≤ B_U * (1 + C_W) ∧ ‖s.2.2‖ ≤ B_Uinv * (1 + C_W) ∧
      ‖diagonal s.2.1‖ ≤ B_lam + C_Φ := by
  dsimp only
  obtain ⟨hΦ, hW⟩ := norm_modalCoeff_and_skew_le V hgap hU hUinv hsep
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  set C_Φ := B_Uinv * ‖V‖ * B_U; set C_W := gap⁻¹ * C_Φ
  have hBU_nn : 0 ≤ B_U := (norm_nonneg _).trans hU
  have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans hUinv
  have hCW_nn : 0 ≤ C_W := by positivity
  have h1 : ‖firstOrderRightVecs U W a‖ ≤ B_U * (1 + C_W) := by
    rw [firstOrderRightVecs_def]
    have hmul : ‖a • (U * W)‖ ≤ 1 * (B_U * C_W) := by
      rw [norm_smul]
      exact mul_le_mul ha1 ((linfty_opNorm_mul U W).trans (mul_le_mul hU hW (norm_nonneg _) hBU_nn))
        (norm_nonneg _) zero_le_one
    linarith [norm_sub_le U (a • (U * W))]
  have h2 : ‖firstOrderLeftVecs Uinv W a‖ ≤ B_Uinv * (1 + C_W) := by
    rw [firstOrderLeftVecs_def]
    have hmul : ‖a • (W * Uinv)‖ ≤ 1 * (C_W * B_Uinv) := by
      rw [norm_smul]
      exact mul_le_mul ha1
        ((linfty_opNorm_mul W Uinv).trans (mul_le_mul hW hUinv (norm_nonneg _) hCW_nn))
        (norm_nonneg _) zero_le_one
    linarith [norm_add_le Uinv (a • (W * Uinv))]
  have h3 : ‖diagonal (firstOrderEigvals lam Φ a)‖ ≤ B_lam + C_Φ := by
    change ‖firstOrderEigvalMatrix lam Φ a‖ ≤ B_lam + C_Φ
    rw [firstOrderEigvalMatrix_eq_add]
    have hD : ‖a • diagonal (diag Φ)‖ ≤ 1 * C_Φ := by
      rw [norm_smul]
      exact mul_le_mul ha1 ((norm_diagonal_diag_le Φ).trans hΦ) (norm_nonneg _) zero_le_one
    have hΛ : ‖diagonal lam‖ ≤ B_lam := by rw [linfty_opNorm_diagonal]; exact hlam
    linarith [norm_add_le (diagonal lam) (a • diagonal (diag Φ))]
  exact ⟨h1, h2, h3⟩

/-- **Global `O(m⁻¹)` homotopy convergence theorem** over `ℝ` or `ℂ` (`[RCLike 𝕜]`): running `m`
steps (`0 < m`) of `bamiehIter` with `a = (m : 𝕜)⁻¹` under uniform bounds `B_U, B_Uinv, B_lam` and
spectral gap `gap > 0` across `k < m` simultaneously controls left/right biorthogonality, matrix
reconstruction, and left/right eigenpair residuals to `O(m⁻¹)`. -/
theorem bamiehIter_convergence [RCLike 𝕜]
    {A₀ U₀ Uinv₀ V : Matrix n n 𝕜} {lam₀ : n → 𝕜} {m : ℕ} {B_U B_Uinv B_lam gap : ℝ} (hm : 0 < m)
    (hA₀ : A₀ = U₀ * diagonal lam₀ * Uinv₀) (hUUinv₀ : U₀ * Uinv₀ = 1) (hUinvU₀ : Uinv₀ * U₀ = 1)
    (hgap : 0 < gap)
    (hBU : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ k).1‖ ≤ B_U)
    (hBUinv : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ k).2.2‖ ≤ B_Uinv)
    (hBlam : ∀ k < m, ‖(bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ k).2.1‖ ≤ B_lam)
    (hsep : ∀ k < m, ∀ i j, i ≠ j → gap ≤ ‖(bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ k).2.1 i -
      (bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ k).2.1 j‖) :
    let s := bamiehIter U₀ lam₀ Uinv₀ V (m : 𝕜)⁻¹ m
    let C_Φ := B_Uinv * ‖V‖ * B_U; let C_W := gap⁻¹ * C_Φ
    let C₁ := C_W ^ 2 * Real.exp (2 * C_W); let C₁' := B_U * B_Uinv * C_W ^ 2
    let K_R := (1 + B_U * B_Uinv) * ‖V‖ * C₁' +
      B_U * B_Uinv * (2 * C_Φ * C_W + (B_lam + C_Φ) * C_W ^ 2)
    ‖s.2.2 * s.1 - 1‖ ≤ C₁ / (m : ℝ) ∧ ‖s.1 * s.2.2 - 1‖ ≤ C₁' / (m : ℝ) ∧
      ‖s.1 * diagonal s.2.1 * s.2.2 - (A₀ + V)‖ ≤ K_R / (m : ℝ) ∧
      ‖(A₀ + V) * s.1 - s.1 * diagonal s.2.1‖ ≤
        (B_U * (1 + C_W) * ((B_lam + C_Φ) * C₁ + K_R)) / (m : ℝ) ∧
      ‖s.2.2 * (A₀ + V) - diagonal s.2.1 * s.2.2‖ ≤
        (B_Uinv * (1 + C_W) * ((B_lam + C_Φ) * C₁ + K_R)) / (m : ℝ) := by
  dsimp only
  set a : 𝕜 := (m : 𝕜)⁻¹; set tr := bamiehIter U₀ lam₀ Uinv₀ V a; set s := tr m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ha_norm : ‖a‖ = (m : ℝ)⁻¹ := by
    rw [show a = (m : 𝕜)⁻¹ from rfl, norm_inv, RCLike.norm_natCast]
  have ha_le : ‖a‖ ≤ (m : ℝ)⁻¹ := ha_norm.le
  have ha_le1 : ‖a‖ ≤ 1 := ha_le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hma : (m • a) • V = V := by rw [nsmul_eq_mul, mul_inv_cancel₀ hm_ne, one_smul]
  have hE := bamiehIter_biorthog_bound hm ha_le hUinvU₀ hgap hBU hBUinv hsep m le_rfl
  have hE' : ‖s.1 * s.2.2 - 1‖ ≤ (B_U * B_Uinv * (gap⁻¹ * (B_Uinv * ‖V‖ * B_U)) ^ 2) / (m : ℝ) := by
    have h := bamiehIter_rightMulLeft_bound hUUinv₀ hgap hBU hBUinv hsep m le_rfl
    rw [ha_norm] at h
    exact h.trans_eq (by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hmul : ∀ x : ℝ, (m : ℝ) * x * (m : ℝ)⁻¹ ^ 2 = x / (m : ℝ) := fun x ↦ by field_simp [hm0]
      exact hmul _)
  have hR : ‖s.1 * diagonal s.2.1 * s.2.2 - (A₀ + V)‖ ≤
      ((1 + B_U * B_Uinv) * ‖V‖ * (B_U * B_Uinv * (gap⁻¹ * (B_Uinv * ‖V‖ * B_U)) ^ 2) +
        B_U * B_Uinv * (2 * (B_Uinv * ‖V‖ * B_U) * (gap⁻¹ * (B_Uinv * ‖V‖ * B_U)) +
          (B_lam + B_Uinv * ‖V‖ * B_U) * (gap⁻¹ * (B_Uinv * ‖V‖ * B_U)) ^ 2)) / (m : ℝ) := by
    have h := bamiehIter_approx_bound hm ha_le hA₀ hUUinv₀ hgap hBU hBUinv hBlam hsep m le_rfl
    rw [hma] at h
    exact h.trans_eq ((fun x : ℝ ↦ by field_simp [hm_pos.ne'] :
      ∀ x : ℝ, (m : ℝ) * (x / (m : ℝ) ^ 2) = x / (m : ℝ)) _)
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; have hpm : p < m := by omega
  have hs_eq : s = bamiehStep (tr p).1 (tr p).2.1 (tr p).2.2 V a := by
    simp only [s, tr, hp, bamiehIter_succ]
  obtain ⟨hUm, hUinvm, hΛm⟩ :=
    bamiehStep_norm_bounds ha_le1 hgap (hBU p hpm) (hBUinv p hpm) (hBlam p hpm) (hsep p hpm)
  rw [← hs_eq] at hUm hUinvm hΛm
  have hBU_nn : 0 ≤ B_U := (norm_nonneg _).trans (hBU p hpm)
  have hBUinv_nn : 0 ≤ B_Uinv := (norm_nonneg _).trans (hBUinv p hpm)
  have hBlam_nn : 0 ≤ B_lam := (norm_nonneg _).trans (hBlam p hpm)
  refine ⟨hE, hE', hR, ?_, ?_⟩
  · rw [rightEigenResidual_eq_of_approx (A₀ + V) s.1 s.2.2 s.2.1]
    exact (((norm_sub_le _ _).trans (add_le_add (norm_mul_three_le _ _ _)
      (linfty_opNorm_mul _ _))).trans (add_le_add (mul_le_mul (mul_le_mul hUm hΛm (norm_nonneg _)
        (by positivity)) hE (norm_nonneg _) (by positivity))
        (mul_le_mul hR hUm (norm_nonneg _) (by positivity)))).trans_eq (by ring)
  · rw [leftEigenResidual_eq_of_approx (A₀ + V) s.1 s.2.2 s.2.1]
    exact (((norm_sub_le _ _).trans (add_le_add (norm_mul_three_le _ _ _)
      (linfty_opNorm_mul _ _))).trans (add_le_add (mul_le_mul (mul_le_mul hE hΛm (norm_nonneg _)
        (by positivity)) hUinvm (norm_nonneg _) (by positivity))
        (mul_le_mul hUinvm hR (norm_nonneg _) (by positivity)))).trans_eq (by ring)

end Convergence
end Homotopy

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Operator

/-- **Concrete `2 × 2` real non-normal matrix witness**: for `A₀ = [[0, 1], [0, 2]]` diagonalized
by `U = [[1, 1], [0, 2]]`, `Uinv = [[1, -1/2], [0, 1/2]]`, `lam = (0, 2)` and
`V = [[0, 0], [1, 0]]`, verifies non-normality, exact diagonalization, first-order eigenvalues
`(-a / 2, 2 + a / 2)`, exact `O(a²)` eigenvalue error `≤ (1 / 2) * a ^ 2` against
`ν(a) = 1 - √(1 + a)` for `|a| ≤ 1/2`, `O(a²)` matrix reconstruction, and two-step Bamieh
homotopy value `-(113 / 256)`. -/
theorem firstOrderPerturbation_twoByTwo_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 1 then 2 else 0
    let Uinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -(1 / 2) else if i = 1 ∧ j = 1 then 1 / 2
      else 0
    let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let Φ := firstOrderModalCoeff U Uinv V; let W := firstOrderModalSkew lam Φ
    A₀ᵀ * A₀ ≠ A₀ * A₀ᵀ ∧ A₀ = U * diagonal lam * Uinv ∧ U * Uinv = 1 ∧ Uinv * U = 1 ∧
      (∀ a : ℝ, firstOrderEigvals lam Φ a 0 = -(a / 2) ∧
        firstOrderEigvals lam Φ a 1 = 2 + a / 2) ∧
      (∀ a : ℝ, |a| ≤ 1 / 2 → let ν := 1 - Real.sqrt (1 + a)
        let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else ν
        (A₀ + a • V) *ᵥ u = ν • u ∧ |ν - firstOrderEigvals lam Φ a 0| ≤ (1 / 2 : ℝ) * a ^ 2) ∧
      (fun a : ℝ ↦ firstOrderRightVecs U W a * firstOrderEigvalMatrix lam Φ a *
          firstOrderLeftVecs Uinv W a - (A₀ + a • V)) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 2) ∧
      (bamiehIter U lam Uinv V (1 / 2 : ℝ) 2).2.1 0 = -(113 / 256 : ℝ) := by
  dsimp only
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  set U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 1 then 2 else 0
  set Uinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -(1 / 2) else if i = 1 ∧ j = 1 then 1 / 2
    else 0
  set lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  set V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  set Φ := firstOrderModalCoeff U Uinv V; set W := firstOrderModalSkew lam Φ
  have hnonnormal : A₀ᵀ * A₀ ≠ A₀ * A₀ᵀ := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [A₀, Matrix.mul_apply] at h00
  have hUUinv : U * Uinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hUinvU : Uinv * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hA₀ : A₀ = U * diagonal lam * Uinv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, U, Uinv, lam, Matrix.mul_apply, Fin.sum_univ_two]
  have hsep : ∀ i j : Fin 2, i ≠ j → lam i ≠ lam j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hΦ : ∀ i j : Fin 2, Φ i j = if i = 0 then -(1 / 2 : ℝ) else 1 / 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [Φ, firstOrderModalCoeff_def, U, Uinv, V, Matrix.mul_apply, Fin.sum_univ_two]
  have heig1 : ∀ a : ℝ, firstOrderEigvals lam Φ a 0 = -(a / 2) ∧
      firstOrderEigvals lam Φ a 1 = 2 + a / 2 := fun a ↦ by
    constructor
    · rw [firstOrderEigvals_apply, hΦ]; simp only [lam, ↓reduceIte]; ring
    · rw [firstOrderEigvals_apply, hΦ]; simp only [lam]; norm_num; ring
  have hexact : ∀ a : ℝ, |a| ≤ 1 / 2 → let ν := 1 - Real.sqrt (1 + a)
      let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else ν
      (A₀ + a • V) *ᵥ u = ν • u ∧ |ν - firstOrderEigvals lam Φ a 0| ≤ (1 / 2 : ℝ) * a ^ 2 := by
    intro a ha; dsimp only
    have ha_lo : -(1 / 2 : ℝ) ≤ a := (abs_le.mp ha).1; have h1a : 0 ≤ 1 + a := by linarith
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt h1a
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 + a) := (Real.le_sqrt (by norm_num) h1a).mpr (by linarith)
    set ν := 1 - Real.sqrt (1 + a)
    have hquad : a + 2 * ν = ν * ν := by
      have : ν * ν - 2 * ν = Real.sqrt (1 + a) ^ 2 - 1 := by simp only [ν]; ring
      linarith
    constructor
    · ext i; fin_cases i
      · simp [A₀, V, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [A₀, V, mulVec, dotProduct, Fin.sum_univ_two]; linarith
    · rw [(heig1 a).1]
      have hden_pos : 0 < 1 + a / 2 + Real.sqrt (1 + a) := by linarith
      have hnum : (1 + a / 2 - Real.sqrt (1 + a)) * (1 + a / 2 + Real.sqrt (1 + a)) = a ^ 2 / 4 :=
        by nlinarith
      have hdiff : ν - -(a / 2) = a ^ 2 / (4 * (1 + a / 2 + Real.sqrt (1 + a))) := by
        rw [show ν - -(a / 2) = 1 + a / 2 - Real.sqrt (1 + a) by simp only [ν]; ring,
          eq_div_iff (by positivity)]; linarith
      rw [hdiff, abs_of_nonneg (div_nonneg (sq_nonneg a) (by positivity)),
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg a]
  have hO := firstOrderApproxMatrix_sub_isBigO_sq (V := V) hA₀ hUUinv hsep
  have hiter2 : (bamiehIter U lam Uinv V (1 / 2 : ℝ) 2).2.1 0 = -(113 / 256 : ℝ) := by
    simp only [bamiehIter_succ, bamiehIter_zero, bamiehStep_def, firstOrderEigvals_apply,
      firstOrderModalCoeff_def, firstOrderRightVecs_def, firstOrderLeftVecs_def,
      firstOrderModalSkew_def, cauchyGapMatrix_def, hadamard_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, U, Uinv, lam, V,
      Matrix.of_apply, smul_eq_mul]
    norm_num
  exact ⟨hnonnormal, hA₀, hUUinv, hUinvU, heig1, hexact, hO, hiter2⟩

/-- **Sharpness counterexample for repeated eigenvalues**: when `lam = (1, 1)` (degenerate
eigenvalue of `A₀ = 1`) and `Φ = [[0, 1], [0, 0]]`, the commutator
`diagonal lam * firstOrderModalSkew lam Φ - firstOrderModalSkew lam Φ * diagonal lam` vanishes,
so it fails to equal `Φ - diagonal (diag Φ) ≠ 0`, showing pairwise spectral separation is
necessary for `diagonal_mul_firstOrderModalSkew_sub`. -/
theorem firstOrderPerturbation_repeatedEig_counterexample :
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    diagonal lam * firstOrderModalSkew lam Φ - firstOrderModalSkew lam Φ * diagonal lam ≠
      Φ - diagonal (diag Φ) := by
  dsimp only; intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.sub_apply, firstOrderModalSkew_apply] at h01

end Witnesses

end Matrix
