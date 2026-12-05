module

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.BlockBanded
public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.OrthogonalSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Block Jacobi Matrices, Commutativity, and Moment Representation

This module constructs the monic and orthonormal block-tridiagonal Jacobi matrices
$\bm{J}_1, \bm{J}_2$ and $\bm{L}_1, \bm{L}_2$ together with the block-diagonal Gram matrices
$\bm{H}, \bm{H}^{1/2}, \bm{H}^{-1}, \bm{H}^{-1/2}$ in the dependent block-banded algebra
`Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ` associated to a normalized positive-definite
bivariate measure $\mu$ on $\Omega \subseteq \mathbb{R}^2$. We prove the square-root similarity
relations $\bm{J}_i = \bm{H}^{1/2} \bm{L}_i \bm{H}^{-1/2}$, the infinite vector three-term
identities $X_i \bm{P} = \bm{J}_i \bm{P}$ and $X_i \widetilde{\bm{P}} = \bm{L}_i \widetilde{\bm{P}}$
($i \in \{1, 2\}$), the algebraic commutativity $\bm{J}_1 \bm{J}_2 = \bm{J}_2 \bm{J}_1$ and
$\bm{L}_1 \bm{L}_2 = \bm{L}_2 \bm{L}_1$ together with all explicit block-entry commutativity
equations, the representation of bivariate moments via powers of block Jacobi matrices
$\omega_{h, k} = (\bm{J}_1^h \bm{J}_2^k)_{(0, 0), (0, 0)}$, and the explicit Lebesgue measure
witness on the compact unit square $[0, 1]^2$.

## Main declarations

* `MeasureTheory.bivMonicJacobi`, `MeasureTheory.bivOrthonormalJacobi`,
  `MeasureTheory.bivGramBlockDiag`, `MeasureTheory.bivGramSqrtBlockDiag`,
  `MeasureTheory.bivGramInvBlockDiag`, `MeasureTheory.bivGramInvSqrtBlockDiag`: monic and
  orthonormal block Jacobi matrices, block-diagonal Gram matrices, conjugation identities, and
  infinite block-vector three-term relations.
* `MeasureTheory.bivMonicJacobi_comm`, `MeasureTheory.bivOrthonormalJacobi_comm`,
  `MeasureTheory.bivMonicJacobi_pow_mul_pow_comm`, `MeasureTheory.bivMonicRecurrenceC_mul_comm`,
  `MeasureTheory.bivMonicRecurrenceD_mul_bivMonicRecurrenceC_comm`,
  `MeasureTheory.bivShift_mul_bivMonicRecurrenceD_comm`: algebraic commutativity of the block
  Jacobi matrices and explicit block-entry symmetry identities.
* `MeasureTheory.bivUnitCoordVec`, `MeasureTheory.bivMoment_eq_pow_bivMonicJacobi_entry`,
  `MeasureTheory.bivMoment_eq_pow_bivMonicJacobi_block`,
  `MeasureTheory.bivMoment_eq_mulSeq_bivUnitCoordVec`,
  `MeasureTheory.pow_bivMonicJacobi_block_mul_bivMonicRecurrenceDSum_add_CSum`: moment
  representation via powers of block Jacobi matrices and the first-column block sum identity.
* `MeasureTheory.bivUnitSquare`, `MeasureTheory.isPosDefBivMeasure_volume_bivUnitSquare`,
  `MeasureTheory.bivMoment_volume_bivUnitSquare`,
  `MeasureTheory.bivMonicOPS_volume_bivUnitSquare_one`,
  `MeasureTheory.bivGramMatrix_volume_bivUnitSquare_one`,
  `MeasureTheory.bivMonicRecurrenceC_volume_bivUnitSquare_one_zero`,
  `MeasureTheory.bivMonicRecurrenceC_volume_bivUnitSquare_one_one`: uniform Lebesgue measure
  witness on $[0, 1]^2$ with explicit moments and degree-`1` orthogonal data.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace MeasureTheory

open MvPolynomial

/-! ### Part 1: Monic & Orthonormal Block Jacobi Matrices and Block-Diagonal Gram Matrices -/

section Defs

/-- Monic block-tridiagonal Jacobi matrix $\bm{J}_i$ (`i : Fin 2`) with superdiagonal blocks
$L_{n, i}$, diagonal blocks $D_{n, i}$, and subdiagonal blocks $C_{n+1, i}$. -/
noncomputable def bivMonicJacobi (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.tridiag (fun n ↦ MvPolynomial.bivShift ℝ n i)
    (fun n ↦ bivMonicRecurrenceD μ Ω n i) (fun n ↦ bivMonicRecurrenceC μ Ω (n + 1) i)

/-- Definitional expansion of `MeasureTheory.bivMonicJacobi`. -/
theorem bivMonicJacobi_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    bivMonicJacobi μ Ω i = Matrix.BlockBanded.tridiag (fun n ↦ MvPolynomial.bivShift ℝ n i)
      (fun n ↦ bivMonicRecurrenceD μ Ω n i) (fun n ↦ bivMonicRecurrenceC μ Ω (n + 1) i) := rfl

@[simp, grind =] theorem block_bivMonicJacobi_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) (n : ℕ) : (bivMonicJacobi μ Ω i).block n n = bivMonicRecurrenceD μ Ω n i := by
  rw [bivMonicJacobi_def, Matrix.BlockBanded.block_tridiag_self]

@[simp, grind =] theorem block_bivMonicJacobi_succ_right (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) (n : ℕ) : (bivMonicJacobi μ Ω i).block n (n + 1) = MvPolynomial.bivShift ℝ n i := by
  rw [bivMonicJacobi_def, Matrix.BlockBanded.block_tridiag_succ_right]

@[simp, grind =] theorem block_bivMonicJacobi_succ_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) (n : ℕ) :
    (bivMonicJacobi μ Ω i).block (n + 1) n = bivMonicRecurrenceC μ Ω (n + 1) i := by
  rw [bivMonicJacobi_def, Matrix.BlockBanded.block_tridiag_succ_left]

/-- Off-tridiagonal blocks of `bivMonicJacobi μ Ω i` vanish. -/
theorem block_bivMonicJacobi_eq_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2)
    {n m : ℕ} (h₁ : m ≠ n) (h₂ : m ≠ n + 1) (h₃ : n ≠ m + 1) :
    (bivMonicJacobi μ Ω i).block n m = 0 := by
  rw [bivMonicJacobi_def]; exact Matrix.BlockBanded.block_tridiag_eq_zero _ _ _ h₁ h₂ h₃

/-- Every monic block Jacobi matrix has block bandwidth at most `1`. -/
theorem isBandwidthLe_bivMonicJacobi_one (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    (bivMonicJacobi μ Ω i).IsBandwidthLe 1 := Matrix.BlockBanded.isBandwidthLe_tridiag_one _ _ _

/-- Orthonormal block-tridiagonal Jacobi matrix $\bm{L}_i$ (`i : Fin 2`) with superdiagonal blocks
$A_{n, i}$, diagonal blocks $B_{n, i}$, and subdiagonal blocks $A_{n, i}^{\top}$. -/
noncomputable def bivOrthonormalJacobi (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.tridiag
    (fun n ↦ bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)
    (fun n ↦ bivOrthonormalRecurrenceB μ Ω (bivOrthonormalOPS μ Ω) n i)
    (fun n ↦ (bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)ᵀ)

/-- Definitional expansion of `MeasureTheory.bivOrthonormalJacobi`. -/
theorem bivOrthonormalJacobi_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    bivOrthonormalJacobi μ Ω i = Matrix.BlockBanded.tridiag
      (fun n ↦ bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)
      (fun n ↦ bivOrthonormalRecurrenceB μ Ω (bivOrthonormalOPS μ Ω) n i)
      (fun n ↦ (bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)ᵀ) := rfl

@[simp, grind =] theorem block_bivOrthonormalJacobi_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) (n : ℕ) : (bivOrthonormalJacobi μ Ω i).block n n =
      bivOrthonormalRecurrenceB μ Ω (bivOrthonormalOPS μ Ω) n i := by
  rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.block_tridiag_self]

@[simp, grind =] theorem block_bivOrthonormalJacobi_succ_right (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (i : Fin 2) (n : ℕ) : (bivOrthonormalJacobi μ Ω i).block n (n + 1) =
      bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i := by
  rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.block_tridiag_succ_right]

@[simp, grind =] theorem block_bivOrthonormalJacobi_succ_left (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (i : Fin 2) (n : ℕ) : (bivOrthonormalJacobi μ Ω i).block (n + 1) n =
      (bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)ᵀ := by
  rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.block_tridiag_succ_left]

/-- Off-tridiagonal blocks of `bivOrthonormalJacobi μ Ω i` vanish. -/
theorem block_bivOrthonormalJacobi_eq_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2)
    {n m : ℕ} (h₁ : m ≠ n) (h₂ : m ≠ n + 1) (h₃ : n ≠ m + 1) :
    (bivOrthonormalJacobi μ Ω i).block n m = 0 := by
  rw [bivOrthonormalJacobi_def]; exact Matrix.BlockBanded.block_tridiag_eq_zero _ _ _ h₁ h₂ h₃

/-- Every orthonormal block Jacobi matrix has block bandwidth at most `1`. -/
theorem isBandwidthLe_bivOrthonormalJacobi_one (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) : (bivOrthonormalJacobi μ Ω i).IsBandwidthLe 1 :=
  Matrix.BlockBanded.isBandwidthLe_tridiag_one _ _ _

/-- Symmetry $\bm{L}_i^{\top} = \bm{L}_i$ of the orthonormal block Jacobi matrix. -/
@[simp] theorem transpose_bivOrthonormalJacobi (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) : (bivOrthonormalJacobi μ Ω i).transpose = bivOrthonormalJacobi μ Ω i := by
  rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.transpose_tridiag]
  simp only [Matrix.transpose_transpose, transpose_bivOrthonormalRecurrenceB]

/-- Block-diagonal infinite Gram matrix $\bm{H}$ with `(n, n)` blocks `bivGramMatrix μ Ω n`. -/
noncomputable def bivGramBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.blockDiag (fun n ↦ bivGramMatrix μ Ω n)

/-- Definitional expansion of `MeasureTheory.bivGramBlockDiag`. -/
theorem bivGramBlockDiag_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramBlockDiag μ Ω = Matrix.BlockBanded.blockDiag (fun n ↦ bivGramMatrix μ Ω n) := rfl

@[simp, grind =] theorem block_bivGramBlockDiag_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (n : ℕ) : (bivGramBlockDiag μ Ω).block n n = bivGramMatrix μ Ω n := by
  rw [bivGramBlockDiag_def, Matrix.BlockBanded.block_blockDiag_self]

/-- Off-diagonal blocks of `bivGramBlockDiag μ Ω` vanish. -/
theorem block_bivGramBlockDiag_of_ne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    {n m : ℕ} (h : n ≠ m) : (bivGramBlockDiag μ Ω).block n m = 0 :=
  Matrix.BlockBanded.block_blockDiag_of_ne _ h

/-- `bivGramBlockDiag μ Ω` has block bandwidth at most `0`. -/
theorem isBandwidthLe_bivGramBlockDiag_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramBlockDiag μ Ω).IsBandwidthLe 0 := Matrix.BlockBanded.isBandwidthLe_blockDiag_zero _

@[simp] theorem transpose_bivGramBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramBlockDiag μ Ω).transpose = bivGramBlockDiag μ Ω := by
  rw [bivGramBlockDiag_def, Matrix.BlockBanded.transpose_blockDiag]
  simp only [bivGramMatrix_transpose]

/-- Block-diagonal Gram square-root matrix $\bm{H}^{1/2}$ with `(n, n)` blocks
`CFC.sqrt (bivGramMatrix μ Ω n)`. -/
noncomputable def bivGramSqrtBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.blockDiag (fun n ↦ CFC.sqrt (bivGramMatrix μ Ω n))

/-- Definitional expansion of `MeasureTheory.bivGramSqrtBlockDiag`. -/
theorem bivGramSqrtBlockDiag_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramSqrtBlockDiag μ Ω =
      Matrix.BlockBanded.blockDiag (fun n ↦ CFC.sqrt (bivGramMatrix μ Ω n)) := rfl

@[simp, grind =] theorem block_bivGramSqrtBlockDiag_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (n : ℕ) : (bivGramSqrtBlockDiag μ Ω).block n n = CFC.sqrt (bivGramMatrix μ Ω n) := by
  rw [bivGramSqrtBlockDiag_def, Matrix.BlockBanded.block_blockDiag_self]

/-- Off-diagonal blocks of `bivGramSqrtBlockDiag μ Ω` vanish. -/
theorem block_bivGramSqrtBlockDiag_of_ne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    {n m : ℕ} (h : n ≠ m) : (bivGramSqrtBlockDiag μ Ω).block n m = 0 :=
  Matrix.BlockBanded.block_blockDiag_of_ne _ h

/-- `bivGramSqrtBlockDiag μ Ω` has block bandwidth at most `0`. -/
theorem isBandwidthLe_bivGramSqrtBlockDiag_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramSqrtBlockDiag μ Ω).IsBandwidthLe 0 := Matrix.BlockBanded.isBandwidthLe_blockDiag_zero _

private lemma cfcSqrt_transpose_real {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) :
    (CFC.sqrt H)ᵀ = CFC.sqrt H := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)).isHermitian.eq]

@[simp] theorem transpose_bivGramSqrtBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramSqrtBlockDiag μ Ω).transpose = bivGramSqrtBlockDiag μ Ω := by
  rw [bivGramSqrtBlockDiag_def, Matrix.BlockBanded.transpose_blockDiag]
  simp only [cfcSqrt_transpose_real]

/-- Block-diagonal inverse Gram matrix $\bm{H}^{-1}$ with `(n, n)` blocks
`(bivGramMatrix μ Ω n)⁻¹`. -/
noncomputable def bivGramInvBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.blockDiag (fun n ↦ (bivGramMatrix μ Ω n)⁻¹)

/-- Definitional expansion of `MeasureTheory.bivGramInvBlockDiag`. -/
theorem bivGramInvBlockDiag_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramInvBlockDiag μ Ω =
      Matrix.BlockBanded.blockDiag (fun n ↦ (bivGramMatrix μ Ω n)⁻¹) := rfl

@[simp, grind =] theorem block_bivGramInvBlockDiag_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (n : ℕ) : (bivGramInvBlockDiag μ Ω).block n n = (bivGramMatrix μ Ω n)⁻¹ := by
  rw [bivGramInvBlockDiag_def, Matrix.BlockBanded.block_blockDiag_self]

/-- Off-diagonal blocks of `bivGramInvBlockDiag μ Ω` vanish. -/
theorem block_bivGramInvBlockDiag_of_ne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    {n m : ℕ} (h : n ≠ m) : (bivGramInvBlockDiag μ Ω).block n m = 0 :=
  Matrix.BlockBanded.block_blockDiag_of_ne _ h

/-- `bivGramInvBlockDiag μ Ω` has block bandwidth at most `0`. -/
theorem isBandwidthLe_bivGramInvBlockDiag_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramInvBlockDiag μ Ω).IsBandwidthLe 0 := Matrix.BlockBanded.isBandwidthLe_blockDiag_zero _

@[simp] theorem transpose_bivGramInvBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramInvBlockDiag μ Ω).transpose = bivGramInvBlockDiag μ Ω := by
  rw [bivGramInvBlockDiag_def, Matrix.BlockBanded.transpose_blockDiag]
  simp only [Matrix.transpose_nonsing_inv, bivGramMatrix_transpose]

/-- Block-diagonal inverse Gram square-root matrix $\bm{H}^{-1/2}$ with `(n, n)` blocks
`(CFC.sqrt (bivGramMatrix μ Ω n))⁻¹`. -/
noncomputable def bivGramInvSqrtBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ :=
  Matrix.BlockBanded.blockDiag (fun n ↦ (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹)

/-- Definitional expansion of `MeasureTheory.bivGramInvSqrtBlockDiag`. -/
theorem bivGramInvSqrtBlockDiag_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramInvSqrtBlockDiag μ Ω =
      Matrix.BlockBanded.blockDiag (fun n ↦ (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹) := rfl

@[simp, grind =] theorem block_bivGramInvSqrtBlockDiag_self (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    (bivGramInvSqrtBlockDiag μ Ω).block n n = (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ := by
  rw [bivGramInvSqrtBlockDiag_def, Matrix.BlockBanded.block_blockDiag_self]

/-- Off-diagonal blocks of `bivGramInvSqrtBlockDiag μ Ω` vanish. -/
theorem block_bivGramInvSqrtBlockDiag_of_ne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    {n m : ℕ} (h : n ≠ m) : (bivGramInvSqrtBlockDiag μ Ω).block n m = 0 :=
  Matrix.BlockBanded.block_blockDiag_of_ne _ h

/-- `bivGramInvSqrtBlockDiag μ Ω` has block bandwidth at most `0`. -/
theorem isBandwidthLe_bivGramInvSqrtBlockDiag_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramInvSqrtBlockDiag μ Ω).IsBandwidthLe 0 :=
  Matrix.BlockBanded.isBandwidthLe_blockDiag_zero _

@[simp] theorem transpose_bivGramInvSqrtBlockDiag (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramInvSqrtBlockDiag μ Ω).transpose = bivGramInvSqrtBlockDiag μ Ω := by
  rw [bivGramInvSqrtBlockDiag_def, Matrix.BlockBanded.transpose_blockDiag]
  simp only [Matrix.transpose_nonsing_inv, cfcSqrt_transpose_real]

private lemma map_algebraMap_eq_bivConstMatrix {m n : Type*} (M : Matrix m n ℝ) :
    M.map (algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) = bivConstMatrix M := Matrix.ext fun _ _ ↦ rfl

/-- Orthonormalization identity $\bm{H}^{-1/2} \bm{P} = \widetilde{\bm{P}}$ in `mulColSeq` form. -/
theorem mulColSeq_bivGramInvSqrtBlockDiag_bivMonicOPS
    (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (bivGramInvSqrtBlockDiag μ Ω).mulColSeq (bivMonicOPS μ Ω) = bivOrthonormalOPS μ Ω := by
  funext n
  rw [bivGramInvSqrtBlockDiag_def, Matrix.BlockBanded.mulColSeq_blockDiag,
    map_algebraMap_eq_bivConstMatrix, bivOrthonormalOPS_def]

end Defs

section PosDefJacobi

variable {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}

private lemma isUnit_det_sqrt_bivGramMatrix (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    IsUnit (CFC.sqrt (bivGramMatrix μ Ω n)).det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hH := posDef_bivGramMatrix hμ n
    have hpos := hH.det_pos
    rw [← CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Right inverse identity $\bm{H} \bm{H}^{-1} = I$ in the block-banded algebra. -/
theorem bivGramBlockDiag_mul_inv (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramBlockDiag μ Ω * bivGramInvBlockDiag μ Ω = 1 := by
  rw [bivGramBlockDiag_def, bivGramInvBlockDiag_def, Matrix.BlockBanded.blockDiag_mul_blockDiag,
    ← Matrix.BlockBanded.blockDiag_one]
  congr 1; funext n; exact Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ n)

/-- Left inverse identity $\bm{H}^{-1} \bm{H} = I$ in the block-banded algebra. -/
theorem bivGramInvBlockDiag_mul (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramInvBlockDiag μ Ω * bivGramBlockDiag μ Ω = 1 := by
  rw [bivGramInvBlockDiag_def, bivGramBlockDiag_def, Matrix.BlockBanded.blockDiag_mul_blockDiag,
    ← Matrix.BlockBanded.blockDiag_one]
  congr 1; funext n; exact Matrix.nonsing_inv_mul _ (isUnit_det_bivGramMatrix hμ n)

/-- Square-root factorization $\bm{H}^{1/2} \bm{H}^{1/2} = \bm{H}$ in the block-banded algebra. -/
theorem bivGramSqrtBlockDiag_mul_self (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramSqrtBlockDiag μ Ω * bivGramSqrtBlockDiag μ Ω = bivGramBlockDiag μ Ω := by
  rw [bivGramSqrtBlockDiag_def, bivGramBlockDiag_def, Matrix.BlockBanded.blockDiag_mul_blockDiag]
  congr 1; funext n; exact CFC.sqrt_mul_sqrt_self _ (posDef_bivGramMatrix hμ n).posSemidef.nonneg

/-- Right inverse identity $\bm{H}^{1/2} \bm{H}^{-1/2} = I$ in the block-banded algebra. -/
theorem bivGramSqrtBlockDiag_mul_inv (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω = 1 := by
  rw [bivGramSqrtBlockDiag_def, bivGramInvSqrtBlockDiag_def,
    Matrix.BlockBanded.blockDiag_mul_blockDiag, ← Matrix.BlockBanded.blockDiag_one]
  congr 1; funext n; exact Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_bivGramMatrix hμ n)

/-- Left inverse identity $\bm{H}^{-1/2} \bm{H}^{1/2} = I$ in the block-banded algebra. -/
theorem bivGramInvSqrtBlockDiag_mul (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramInvSqrtBlockDiag μ Ω * bivGramSqrtBlockDiag μ Ω = 1 := by
  rw [bivGramInvSqrtBlockDiag_def, bivGramSqrtBlockDiag_def,
    Matrix.BlockBanded.blockDiag_mul_blockDiag, ← Matrix.BlockBanded.blockDiag_one]
  congr 1; funext n; exact Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_bivGramMatrix hμ n)

/-- Inverse square-root factorization $\bm{H}^{-1/2} \bm{H}^{-1/2} = \bm{H}^{-1}$. -/
theorem bivGramInvSqrtBlockDiag_mul_self (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramInvSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω = bivGramInvBlockDiag μ Ω := by
  calc
    bivGramInvSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω =
        bivGramInvSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω *
          (bivGramBlockDiag μ Ω * bivGramInvBlockDiag μ Ω) := by
      rw [bivGramBlockDiag_mul_inv hμ, mul_one]
    _ = bivGramInvSqrtBlockDiag μ Ω *
          (bivGramInvSqrtBlockDiag μ Ω *
            (bivGramSqrtBlockDiag μ Ω * bivGramSqrtBlockDiag μ Ω)) *
          bivGramInvBlockDiag μ Ω := by
      rw [bivGramSqrtBlockDiag_mul_self hμ]; simp only [mul_assoc]
    _ = bivGramInvBlockDiag μ Ω := by
      rw [← mul_assoc (bivGramInvSqrtBlockDiag μ Ω) (bivGramSqrtBlockDiag μ Ω),
        bivGramInvSqrtBlockDiag_mul hμ, one_mul, bivGramInvSqrtBlockDiag_mul hμ, one_mul]

/-- Recovery identity $\bm{H}^{1/2} \widetilde{\bm{P}} = \bm{P}$ in `mulColSeq` form. -/
theorem mulColSeq_bivGramSqrtBlockDiag_bivOrthonormalOPS (hμ : IsPosDefBivMeasure μ Ω) :
    (bivGramSqrtBlockDiag μ Ω).mulColSeq (bivOrthonormalOPS μ Ω) = bivMonicOPS μ Ω := by
  rw [← mulColSeq_bivGramInvSqrtBlockDiag_bivMonicOPS, ← Matrix.BlockBanded.mulColSeq_mul,
    bivGramSqrtBlockDiag_mul_inv hμ, Matrix.BlockBanded.mulColSeq_one]

private lemma block_blockDiag_mul_blockDiag {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (D₁ D₂ : (n : ℕ) → Matrix (ι n) (ι n) ℝ) (M : Matrix.BlockBanded ι ℝ) (n m : ℕ) :
    (Matrix.BlockBanded.blockDiag D₁ * M * Matrix.BlockBanded.blockDiag D₂).block n m =
      D₁ n * M.block n m * D₂ m := by
  have hleft : (Matrix.BlockBanded.blockDiag D₁ * M).block n m = D₁ n * M.block n m := by
    rw [Matrix.BlockBanded.block_mul_of_left M (Matrix.BlockBanded.isBandwidthLe_blockDiag_zero D₁),
      Finset.sum_eq_single n]
    · rw [Matrix.BlockBanded.block_blockDiag_self]
    · intro k _ hkn
      rw [Matrix.BlockBanded.block_blockDiag_of_ne D₁ hkn.symm, Matrix.zero_mul]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  rw [Matrix.BlockBanded.block_mul_of_right _ (Matrix.BlockBanded.isBandwidthLe_blockDiag_zero D₂),
    Finset.sum_eq_single m]
  · rw [hleft, Matrix.BlockBanded.block_blockDiag_self]
  · intro k _ hkm
    rw [Matrix.BlockBanded.block_blockDiag_of_ne D₂ hkm, Matrix.mul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

/-- Similarity identity $\bm{L}_i = \bm{H}^{-1/2} \bm{J}_i \bm{H}^{1/2}$ relating the orthonormal
and monic block Jacobi matrices. -/
theorem bivOrthonormalJacobi_eq_conj (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) :
    bivOrthonormalJacobi μ Ω i =
      bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω i * bivGramSqrtBlockDiag μ Ω := by
  refine Matrix.BlockBanded.ext_block fun n m ↦ ?_
  rw [bivGramInvSqrtBlockDiag_def, bivGramSqrtBlockDiag_def, block_blockDiag_mul_blockDiag]
  rcases eq_or_ne m n with rfl | h₁
  · rw [block_bivOrthonormalJacobi_self, block_bivMonicJacobi_self,
      bivOrthonormalRecurrenceB_bivOrthonormalOPS hμ m i]
  · rcases eq_or_ne m (n + 1) with rfl | h₂
    · rw [block_bivOrthonormalJacobi_succ_right, block_bivMonicJacobi_succ_right,
        bivOrthonormalRecurrenceA_bivOrthonormalOPS hμ n i]
    · rcases eq_or_ne n (m + 1) with rfl | h₃
      · rw [block_bivOrthonormalJacobi_succ_left, block_bivMonicJacobi_succ_left,
          transpose_bivOrthonormalRecurrenceA_bivOrthonormalOPS hμ m i]
      · rw [block_bivOrthonormalJacobi_eq_zero μ Ω i h₁ h₂ h₃,
          block_bivMonicJacobi_eq_zero μ Ω i h₁ h₂ h₃, Matrix.mul_zero, Matrix.zero_mul]

/-- Similarity identity $\bm{J}_i = \bm{H}^{1/2} \bm{L}_i \bm{H}^{-1/2}$ relating the monic and
orthonormal block Jacobi matrices. -/
theorem bivMonicJacobi_eq_conj (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) :
    bivMonicJacobi μ Ω i =
      bivGramSqrtBlockDiag μ Ω * bivOrthonormalJacobi μ Ω i * bivGramInvSqrtBlockDiag μ Ω := by
  rw [bivOrthonormalJacobi_eq_conj hμ i]
  calc
    bivMonicJacobi μ Ω i =
        (bivGramSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω) * bivMonicJacobi μ Ω i *
          (bivGramSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω) := by
      rw [bivGramSqrtBlockDiag_mul_inv hμ, one_mul, mul_one]
    _ = bivGramSqrtBlockDiag μ Ω *
          (bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω i * bivGramSqrtBlockDiag μ Ω) *
          bivGramInvSqrtBlockDiag μ Ω := by
      simp only [mul_assoc]

/-- Infinite vector three-term relation $\bm{J}_i \bm{P} = X_i \bm{P}$ for the monic OPS. -/
theorem mulColSeq_bivMonicJacobi (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) :
    (bivMonicJacobi μ Ω i).mulColSeq (bivMonicOPS μ Ω) =
      fun n ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n := by
  funext n
  cases n with
  | zero =>
    rw [bivMonicJacobi_def, Matrix.BlockBanded.mulColSeq_tridiag_zero,
      map_algebraMap_eq_bivConstMatrix, map_algebraMap_eq_bivConstMatrix,
      ← X_smul_bivMonicOPS_zero hμ i]
  | succ n =>
    rw [bivMonicJacobi_def, Matrix.BlockBanded.mulColSeq_tridiag_succ,
      map_algebraMap_eq_bivConstMatrix, map_algebraMap_eq_bivConstMatrix,
      map_algebraMap_eq_bivConstMatrix, ← X_smul_bivMonicOPS_succ hμ n i]

/-- Infinite vector three-term relation $\bm{L}_i \widetilde{\bm{P}} = X_i \widetilde{\bm{P}}$ for
the orthonormal OPS. -/
theorem mulColSeq_bivOrthonormalJacobi (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) :
    (bivOrthonormalJacobi μ Ω i).mulColSeq (bivOrthonormalOPS μ Ω) =
      fun n ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) • bivOrthonormalOPS μ Ω n := by
  have hP := isOrthonormalBivPolySystem_bivOrthonormalOPS hμ
  funext n
  cases n with
  | zero =>
    rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.mulColSeq_tridiag_zero,
      map_algebraMap_eq_bivConstMatrix, map_algebraMap_eq_bivConstMatrix, ← hP.X_smul_zero hμ i]
  | succ n =>
    rw [bivOrthonormalJacobi_def, Matrix.BlockBanded.mulColSeq_tridiag_succ,
      map_algebraMap_eq_bivConstMatrix, map_algebraMap_eq_bivConstMatrix,
      map_algebraMap_eq_bivConstMatrix, ← hP.X_smul_succ hμ n i]

/-- Power action $\bm{J}_i^m \bm{P} = X_i^m \bm{P}$ of a single monic block Jacobi matrix. -/
theorem mulColSeq_pow_bivMonicJacobi_single (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) (m : ℕ) :
    ((bivMonicJacobi μ Ω i) ^ m).mulColSeq (bivMonicOPS μ Ω) =
      fun n ↦ ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ m) • bivMonicOPS μ Ω n := by
  induction m with
  | zero =>
    funext n; rw [pow_zero, pow_zero, Matrix.BlockBanded.mulColSeq_one, one_smul]
  | succ m ih =>
    rw [pow_succ, Matrix.BlockBanded.mulColSeq_mul, mulColSeq_bivMonicJacobi hμ i,
      Matrix.BlockBanded.mulColSeq_smul_right, ih]
    funext n; rw [smul_smul, pow_succ']

/-- Mixed-power action $\bm{J}_0^h \bm{J}_1^k \bm{P} = X_0^h X_1^k \bm{P}$ on the monic OPS. -/
theorem mulColSeq_pow_bivMonicJacobi (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    ((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k).mulColSeq (bivMonicOPS μ Ω) =
      fun n ↦ ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ h * MvPolynomial.X 1 ^ k) •
        bivMonicOPS μ Ω n := by
  rw [Matrix.BlockBanded.mulColSeq_mul, mulColSeq_pow_bivMonicJacobi_single hμ 1 k,
    Matrix.BlockBanded.mulColSeq_smul_right, mulColSeq_pow_bivMonicJacobi_single hμ 0 h]
  funext n; rw [smul_smul, mul_comm]

/-! ### Part 2: Block-Entry Commutativity and Algebraic Jacobi Commutativity -/

/-- Algebraic commutativity $\bm{J}_0 \bm{J}_1 = \bm{J}_1 \bm{J}_0$ of the monic block Jacobi
matrices in `Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ`. -/
theorem bivMonicJacobi_comm (hμ : IsPosDefBivMeasure μ Ω) :
    bivMonicJacobi μ Ω 0 * bivMonicJacobi μ Ω 1 =
      bivMonicJacobi μ Ω 1 * bivMonicJacobi μ Ω 0 := by
  have hb01 : (bivMonicJacobi μ Ω 0 * bivMonicJacobi μ Ω 1).IsBandwidthLe 2 :=
    (isBandwidthLe_bivMonicJacobi_one μ Ω 0).mul (isBandwidthLe_bivMonicJacobi_one μ Ω 1)
  have hb10 : (bivMonicJacobi μ Ω 1 * bivMonicJacobi μ Ω 0).IsBandwidthLe 2 :=
    (isBandwidthLe_bivMonicJacobi_one μ Ω 1).mul (isBandwidthLe_bivMonicJacobi_one μ Ω 0)
  have hact : (bivMonicJacobi μ Ω 0 * bivMonicJacobi μ Ω 1).mulColSeq (bivMonicOPS μ Ω) =
      (bivMonicJacobi μ Ω 1 * bivMonicJacobi μ Ω 0).mulColSeq (bivMonicOPS μ Ω) := by
    rw [Matrix.BlockBanded.mulColSeq_mul, Matrix.BlockBanded.mulColSeq_mul,
      mulColSeq_bivMonicJacobi hμ 1, mulColSeq_bivMonicJacobi hμ 0,
      Matrix.BlockBanded.mulColSeq_smul_right, Matrix.BlockBanded.mulColSeq_smul_right,
      mulColSeq_bivMonicJacobi hμ 0, mulColSeq_bivMonicJacobi hμ 1]
    funext n; rw [smul_smul, smul_smul, mul_comm]
  refine Matrix.BlockBanded.ext_block fun n m ↦ ?_
  by_cases hm : m < n + 3
  · have hrow := congr_fun hact n
    rw [Matrix.BlockBanded.mulColSeq_eq_sum_map_mul_of_isBandwidthLe hb01,
      Matrix.BlockBanded.mulColSeq_eq_sum_map_mul_of_isBandwidthLe hb10] at hrow
    simp_rw [map_algebraMap_eq_bivConstMatrix] at hrow
    exact (isMonicBivPolySystem_bivMonicOPS μ Ω).isBivPolySystem.eq_of_sum_mul_eq hrow m hm
  · rw [hb01 n m (by omega), hb10 n m (by omega)]

/-- Algebraic commutativity $\bm{L}_0 \bm{L}_1 = \bm{L}_1 \bm{L}_0$ of the orthonormal block Jacobi
matrices in `Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ`. -/
theorem bivOrthonormalJacobi_comm (hμ : IsPosDefBivMeasure μ Ω) :
    bivOrthonormalJacobi μ Ω 0 * bivOrthonormalJacobi μ Ω 1 =
      bivOrthonormalJacobi μ Ω 1 * bivOrthonormalJacobi μ Ω 0 := by
  rw [bivOrthonormalJacobi_eq_conj hμ 0, bivOrthonormalJacobi_eq_conj hμ 1]
  calc
    (bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω 0 * bivGramSqrtBlockDiag μ Ω) *
        (bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω 1 * bivGramSqrtBlockDiag μ Ω) =
      bivGramInvSqrtBlockDiag μ Ω *
        (bivMonicJacobi μ Ω 0 * (bivGramSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω) *
          bivMonicJacobi μ Ω 1) * bivGramSqrtBlockDiag μ Ω := by
      simp only [mul_assoc]
    _ = bivGramInvSqrtBlockDiag μ Ω *
          (bivMonicJacobi μ Ω 1 * (bivGramSqrtBlockDiag μ Ω * bivGramInvSqrtBlockDiag μ Ω) *
            bivMonicJacobi μ Ω 0) * bivGramSqrtBlockDiag μ Ω := by
      rw [bivGramSqrtBlockDiag_mul_inv hμ, mul_one, mul_one, bivMonicJacobi_comm hμ]
    _ = (bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω 1 * bivGramSqrtBlockDiag μ Ω) *
          (bivGramInvSqrtBlockDiag μ Ω * bivMonicJacobi μ Ω 0 * bivGramSqrtBlockDiag μ Ω) := by
      simp only [mul_assoc]

/-- Commutativity of powers $\bm{J}_0^h \bm{J}_1^k = \bm{J}_1^k \bm{J}_0^h$ for all `h, k : ℕ`. -/
theorem bivMonicJacobi_pow_mul_pow_comm (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    (bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k =
      (bivMonicJacobi μ Ω 1) ^ k * (bivMonicJacobi μ Ω 0) ^ h :=
  (Commute.pow_pow (bivMonicJacobi_comm hμ) h k).eq

/-- Commutativity of powers $\bm{L}_0^h \bm{L}_1^k = \bm{L}_1^k \bm{L}_0^h$ for all `h, k : ℕ`. -/
theorem bivOrthonormalJacobi_pow_mul_pow_comm (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    (bivOrthonormalJacobi μ Ω 0) ^ h * (bivOrthonormalJacobi μ Ω 1) ^ k =
      (bivOrthonormalJacobi μ Ω 1) ^ k * (bivOrthonormalJacobi μ Ω 0) ^ h :=
  (Commute.pow_pow (bivOrthonormalJacobi_comm hμ) h k).eq

private lemma block_bivMonicJacobi_mul_succ_succ_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i j : Fin 2) (n : ℕ) :
    (bivMonicJacobi μ Ω i * bivMonicJacobi μ Ω j).block (n + 2) n =
      bivMonicRecurrenceC μ Ω (n + 2) i * bivMonicRecurrenceC μ Ω (n + 1) j := by
  rw [Matrix.BlockBanded.block_mul_of_left _ (isBandwidthLe_bivMonicJacobi_one μ Ω i),
    Finset.sum_eq_single (n + 1)]
  · rw [block_bivMonicJacobi_succ_left, block_bivMonicJacobi_succ_left]
  · intro k hk hkn1; rw [Finset.mem_range] at hk
    rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
    · rw [block_bivMonicJacobi_eq_zero μ Ω i (by omega) (by omega) (by omega), Matrix.zero_mul]
    · exact absurd rfl hkn1
    · rw [block_bivMonicJacobi_eq_zero μ Ω j (by omega) (by omega) (by omega), Matrix.mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- First block-entry commutativity relation $C_{n+1, 0} C_{n, 1} = C_{n+1, 1} C_{n, 0}$ for all
`n : ℕ` (reading off block `(n + 2, n)` of $\bm{J}_0 \bm{J}_1 = \bm{J}_1 \bm{J}_0$ for `n ≥ 1`, and
vanishing at `n = 0`). -/
theorem bivMonicRecurrenceC_mul_comm (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    bivMonicRecurrenceC μ Ω (n + 1) 0 * bivMonicRecurrenceC μ Ω n 1 =
      bivMonicRecurrenceC μ Ω (n + 1) 1 * bivMonicRecurrenceC μ Ω n 0 := by
  cases n with
  | zero => simp
  | succ m =>
    simpa only [block_bivMonicJacobi_mul_succ_succ_left] using
      congr_arg (fun M ↦ M.block (m + 2) m) (bivMonicJacobi_comm hμ)

/-- Summed subdiagonal commutativity $C^{\mathrm{sum}}_{n+1} C_{n, i} =
C_{n+1, i} C^{\mathrm{sum}}_n$ for all `n : ℕ` and `i : Fin 2`. -/
theorem bivMonicRecurrenceCSum_mul_bivMonicRecurrenceC
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivMonicRecurrenceCSum μ Ω (n + 1) * bivMonicRecurrenceC μ Ω n i =
      bivMonicRecurrenceC μ Ω (n + 1) i * bivMonicRecurrenceCSum μ Ω n := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, bivMonicRecurrenceCSum_def,
    Matrix.add_mul, Matrix.mul_add]
  · rw [← bivMonicRecurrenceC_mul_comm hμ n]
  · rw [bivMonicRecurrenceC_mul_comm hμ n]

private lemma block_bivMonicJacobi_mul_succ_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i j : Fin 2) (n : ℕ) :
    (bivMonicJacobi μ Ω i * bivMonicJacobi μ Ω j).block (n + 1) n =
      bivMonicRecurrenceD μ Ω (n + 1) i * bivMonicRecurrenceC μ Ω (n + 1) j +
        bivMonicRecurrenceC μ Ω (n + 1) i * bivMonicRecurrenceD μ Ω n j := by
  rw [Matrix.BlockBanded.block_mul_of_left _ (isBandwidthLe_bivMonicJacobi_one μ Ω i),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      (bivMonicJacobi μ Ω i).block (n + 1) k * (bivMonicJacobi μ Ω j).block k n = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [block_bivMonicJacobi_eq_zero μ Ω i (by omega) (by omega) (by omega), Matrix.zero_mul]
  rw [hzero, zero_add, block_bivMonicJacobi_succ_left, block_bivMonicJacobi_self,
    block_bivMonicJacobi_self, block_bivMonicJacobi_succ_left,
    block_bivMonicJacobi_eq_zero μ Ω j (by omega) (by omega) (by omega), Matrix.mul_zero, add_zero]
  exact add_comm _ _

/-- Second block-entry commutativity relation
$D_{n+1, 0} C_{n+1, 1} + C_{n+1, 0} D_{n, 1} = D_{n+1, 1} C_{n+1, 0} + C_{n+1, 1} D_{n, 0}$. -/
theorem bivMonicRecurrenceD_mul_bivMonicRecurrenceC_comm
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    bivMonicRecurrenceD μ Ω (n + 1) 0 * bivMonicRecurrenceC μ Ω (n + 1) 1 +
        bivMonicRecurrenceC μ Ω (n + 1) 0 * bivMonicRecurrenceD μ Ω n 1 =
      bivMonicRecurrenceD μ Ω (n + 1) 1 * bivMonicRecurrenceC μ Ω (n + 1) 0 +
        bivMonicRecurrenceC μ Ω (n + 1) 1 * bivMonicRecurrenceD μ Ω n 0 := by
  have hblk := congr_arg (fun M ↦ M.block (n + 1) n) (bivMonicJacobi_comm hμ)
  simpa only [block_bivMonicJacobi_mul_succ_left] using hblk

/-- Rearranged subdiagonal-diagonal commutator identity
$C_{n+1, i} D^{\mathrm{sum}}_n - D^{\mathrm{sum}}_{n+1} C_{n+1, i} =
C^{\mathrm{sum}}_{n+1} D_{n, i} - D_{n+1, i} C^{\mathrm{sum}}_{n+1}$. -/
theorem bivMonicRecurrenceC_mul_bivMonicRecurrenceDSum_sub
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivMonicRecurrenceC μ Ω (n + 1) i * bivMonicRecurrenceDSum μ Ω n -
        bivMonicRecurrenceDSum μ Ω (n + 1) * bivMonicRecurrenceC μ Ω (n + 1) i =
      bivMonicRecurrenceCSum μ Ω (n + 1) * bivMonicRecurrenceD μ Ω n i -
        bivMonicRecurrenceD μ Ω (n + 1) i * bivMonicRecurrenceCSum μ Ω (n + 1) := by
  have hcomm := bivMonicRecurrenceD_mul_bivMonicRecurrenceC_comm hμ n
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, bivMonicRecurrenceDSum_def,
      bivMonicRecurrenceCSum_def, Matrix.mul_add, Matrix.add_mul]
  · rw [eq_sub_of_add_eq' hcomm]; abel_nf
  · rw [eq_sub_of_add_eq hcomm.symm]; abel_nf

private lemma block_bivMonicJacobi_mul_zero_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i j : Fin 2) :
    (bivMonicJacobi μ Ω i * bivMonicJacobi μ Ω j).block 0 0 =
      MvPolynomial.bivShift ℝ 0 i * bivMonicRecurrenceC μ Ω 1 j +
        bivMonicRecurrenceD μ Ω 0 i * bivMonicRecurrenceD μ Ω 0 j := by
  rw [Matrix.BlockBanded.block_mul_of_left _ (isBandwidthLe_bivMonicJacobi_one μ Ω i),
    Finset.sum_range_succ, Finset.sum_range_one, block_bivMonicJacobi_self,
    block_bivMonicJacobi_self, block_bivMonicJacobi_succ_right, block_bivMonicJacobi_succ_left]
  exact add_comm _ _

/-- Third block-entry commutativity relation at degree `0`:
$L_{0, 0} C_{1, 1} + D_{0, 0} D_{0, 1} = L_{0, 1} C_{1, 0} + D_{0, 1} D_{0, 0}$. -/
theorem bivShift_mul_bivMonicRecurrenceC_add_bivMonicRecurrenceD_zero_comm
    (hμ : IsPosDefBivMeasure μ Ω) :
    MvPolynomial.bivShift ℝ 0 0 * bivMonicRecurrenceC μ Ω 1 1 +
        bivMonicRecurrenceD μ Ω 0 0 * bivMonicRecurrenceD μ Ω 0 1 =
      MvPolynomial.bivShift ℝ 0 1 * bivMonicRecurrenceC μ Ω 1 0 +
        bivMonicRecurrenceD μ Ω 0 1 * bivMonicRecurrenceD μ Ω 0 0 := by
  simpa only [block_bivMonicJacobi_mul_zero_zero] using
    congr_arg (fun M ↦ M.block 0 0) (bivMonicJacobi_comm hμ)

private lemma block_bivMonicJacobi_mul_succ_self (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i j : Fin 2) (n : ℕ) :
    (bivMonicJacobi μ Ω i * bivMonicJacobi μ Ω j).block (n + 1) (n + 1) =
      MvPolynomial.bivShift ℝ (n + 1) i * bivMonicRecurrenceC μ Ω (n + 2) j +
        bivMonicRecurrenceD μ Ω (n + 1) i * bivMonicRecurrenceD μ Ω (n + 1) j +
        bivMonicRecurrenceC μ Ω (n + 1) i * MvPolynomial.bivShift ℝ n j := by
  rw [Matrix.BlockBanded.block_mul_of_left _ (isBandwidthLe_bivMonicJacobi_one μ Ω i),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      (bivMonicJacobi μ Ω i).block (n + 1) k * (bivMonicJacobi μ Ω j).block k (n + 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [block_bivMonicJacobi_eq_zero μ Ω i (by omega) (by omega) (by omega), Matrix.zero_mul]
  rw [hzero, zero_add, block_bivMonicJacobi_succ_left, block_bivMonicJacobi_succ_right,
    block_bivMonicJacobi_self, block_bivMonicJacobi_self, block_bivMonicJacobi_succ_right,
    block_bivMonicJacobi_succ_left]; abel

/-- Third block-entry commutativity relation at degree `n + 1`:
$L_{n+1, 0} C_{n+2, 1} + D_{n+1, 0} D_{n+1, 1} + C_{n+1, 0} L_{n, 1} =
L_{n+1, 1} C_{n+2, 0} + D_{n+1, 1} D_{n+1, 0} + C_{n+1, 1} L_{n, 0}$. -/
theorem bivShift_mul_bivMonicRecurrenceC_add_bivMonicRecurrenceD_succ_comm
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    MvPolynomial.bivShift ℝ (n + 1) 0 * bivMonicRecurrenceC μ Ω (n + 2) 1 +
        bivMonicRecurrenceD μ Ω (n + 1) 0 * bivMonicRecurrenceD μ Ω (n + 1) 1 +
        bivMonicRecurrenceC μ Ω (n + 1) 0 * MvPolynomial.bivShift ℝ n 1 =
      MvPolynomial.bivShift ℝ (n + 1) 1 * bivMonicRecurrenceC μ Ω (n + 2) 0 +
        bivMonicRecurrenceD μ Ω (n + 1) 1 * bivMonicRecurrenceD μ Ω (n + 1) 0 +
        bivMonicRecurrenceC μ Ω (n + 1) 1 * MvPolynomial.bivShift ℝ n 0 := by
  simpa only [block_bivMonicJacobi_mul_succ_self] using
    congr_arg (fun M ↦ M.block (n + 1) (n + 1)) (bivMonicJacobi_comm hμ)

private lemma block_bivMonicJacobi_mul_succ_right (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i j : Fin 2) (n : ℕ) :
    (bivMonicJacobi μ Ω i * bivMonicJacobi μ Ω j).block n (n + 1) =
      MvPolynomial.bivShift ℝ n i * bivMonicRecurrenceD μ Ω (n + 1) j +
        bivMonicRecurrenceD μ Ω n i * MvPolynomial.bivShift ℝ n j := by
  rw [Matrix.BlockBanded.block_mul_of_left _ (isBandwidthLe_bivMonicJacobi_one μ Ω i),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      (bivMonicJacobi μ Ω i).block n k * (bivMonicJacobi μ Ω j).block k (n + 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [block_bivMonicJacobi_eq_zero μ Ω j (by omega) (by omega) (by omega), Matrix.mul_zero]
  rw [hzero, zero_add, block_bivMonicJacobi_self, block_bivMonicJacobi_succ_right,
    block_bivMonicJacobi_succ_right, block_bivMonicJacobi_self]
  exact add_comm _ _

/-- Fourth block-entry commutativity relation (superdiagonal block `(n, n + 1)`):
$L_{n, 0} D_{n+1, 1} + D_{n, 0} L_{n, 1} = L_{n, 1} D_{n+1, 0} + D_{n, 1} L_{n, 0}$. -/
theorem bivShift_mul_bivMonicRecurrenceD_comm (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    MvPolynomial.bivShift ℝ n 0 * bivMonicRecurrenceD μ Ω (n + 1) 1 +
        bivMonicRecurrenceD μ Ω n 0 * MvPolynomial.bivShift ℝ n 1 =
      MvPolynomial.bivShift ℝ n 1 * bivMonicRecurrenceD μ Ω (n + 1) 0 +
        bivMonicRecurrenceD μ Ω n 1 * MvPolynomial.bivShift ℝ n 0 := by
  simpa only [block_bivMonicJacobi_mul_succ_right] using
    congr_arg (fun M ↦ M.block n (n + 1)) (bivMonicJacobi_comm hμ)

/-- Explicit degree-`0` first-coordinate diagonal recurrence formula
$(D_{0, 0})_{0, 0} = (D_{1, 0})_{1, 1} - (D_{1, 1})_{0, 1}$ deduced from superdiagonal
commutativity at `n = 0`. -/
theorem bivMonicRecurrenceD_zero_zero_apply (hμ : IsPosDefBivMeasure μ Ω) :
    (bivMonicRecurrenceD μ Ω 0 0) 0 0 =
      (bivMonicRecurrenceD μ Ω 1 0) 1 1 - (bivMonicRecurrenceD μ Ω 1 1) 0 1 := by
  have h := congr_arg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1)
    (bivShift_mul_bivMonicRecurrenceD_comm hμ 0)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, bivShift_zero, bivShift_one, bivShift₁_apply, bivShift₂_apply, Fin.val_zero,
    Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one] at h
  norm_num at h
  change (bivMonicRecurrenceD μ Ω 1 1) 0 1 + (bivMonicRecurrenceD μ Ω 0 0) 0 0 =
    (bivMonicRecurrenceD μ Ω 1 0) 1 1 at h
  linarith

/-- Explicit degree-`0` second-coordinate diagonal recurrence formula
$(D_{0, 1})_{0, 0} = (D_{1, 1})_{0, 0} - (D_{1, 0})_{1, 0}$ deduced from superdiagonal
commutativity at `n = 0`. -/
theorem bivMonicRecurrenceD_zero_one_apply (hμ : IsPosDefBivMeasure μ Ω) :
    (bivMonicRecurrenceD μ Ω 0 1) 0 0 =
      (bivMonicRecurrenceD μ Ω 1 1) 0 0 - (bivMonicRecurrenceD μ Ω 1 0) 1 0 := by
  have h := congr_arg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0)
    (bivShift_mul_bivMonicRecurrenceD_comm hμ 0)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, bivShift_zero, bivShift_one, bivShift₁_apply, bivShift₂_apply, Fin.val_zero,
    Fin.val_succ, Fin.succ_zero_eq_one] at h
  norm_num at h
  change (bivMonicRecurrenceD μ Ω 1 1) 0 0 =
    (bivMonicRecurrenceD μ Ω 1 0) 1 0 + (bivMonicRecurrenceD μ Ω 0 1) 0 0 at h
  linarith

end PosDefJacobi

/-! ### Part 3: Moment Representation via Powers of Block Jacobi Matrices -/

section Moments

/-- Unit coordinate vector $e_{(0, 0)}$ on `Sigma (fun n ↦ Fin (n + 1))` equal to `1` at
`⟨0, 0⟩` and `0` elsewhere. -/
def bivUnitCoordVec : Sigma (fun n ↦ Fin (n + 1)) → ℝ := fun u ↦ if u = ⟨0, 0⟩ then 1 else 0

/-- Definitional expansion of `MeasureTheory.bivUnitCoordVec`. -/
theorem bivUnitCoordVec_def (u : Sigma (fun n ↦ Fin (n + 1))) :
    bivUnitCoordVec u = if u = ⟨0, 0⟩ then 1 else 0 := rfl

@[simp, grind =] theorem bivUnitCoordVec_zero_zero : bivUnitCoordVec ⟨0, 0⟩ = 1 := rfl

/-- `bivUnitCoordVec` vanishes away from `⟨0, 0⟩`. -/
theorem bivUnitCoordVec_of_ne {u : Sigma (fun n ↦ Fin (n + 1))} (hu : u ≠ ⟨0, 0⟩) :
    bivUnitCoordVec u = 0 := ite_eq_right hu

@[simp] theorem mulSeq_bivUnitCoordVec (M : Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ)
    (u : Sigma (fun n ↦ Fin (n + 1))) : M.mulSeq bivUnitCoordVec u = M u ⟨0, 0⟩ := by
  rw [Matrix.BlockBanded.mulSeq_def, finsum_eq_single _ ⟨0, 0⟩]
  · simp
  · intro w hw; rw [bivUnitCoordVec_of_ne hw, mul_zero]

variable {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}

/-- Representation of bivariate moments via the `(0, 0)` block of $\bm{J}_0^h \bm{J}_1^k$:
$\omega_{h, k} = ((\bm{J}_0^h \bm{J}_1^k)_{0, 0})_{0, 0}$. -/
theorem bivMoment_eq_pow_bivMonicJacobi_block (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    bivMoment μ Ω h k =
      (((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k).block 0 0) 0 0 := by
  let M := (bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k
  have hbM : M.IsBandwidthLe (h + k) := by
    simpa only [Nat.mul_one] using
      ((isBandwidthLe_bivMonicJacobi_one μ Ω 0).pow h).mul
        ((isBandwidthLe_bivMonicJacobi_one μ Ω 1).pow k)
  have hrow := congr_fun (mulColSeq_pow_bivMonicJacobi hμ h k) 0
  change M.mulColSeq (bivMonicOPS μ Ω) 0 = _ at hrow
  rw [Matrix.BlockBanded.mulColSeq_eq_sum_map_mul_of_isBandwidthLe hbM] at hrow
  simp_rw [map_algebraMap_eq_bivConstMatrix] at hrow
  have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (bivMonicOPS μ Ω 0)ᵀ) hrow
  rw [bivMatrixInner_sum_left hμ, Finset.sum_eq_single 0] at hpair
  · rw [bivMatrixInner_bivConstMatrix_mul_left hμ, ← bivGramMatrix_def, bivGramMatrix_zero hμ,
      Matrix.mul_one] at hpair
    have h00 := congr_arg (fun A ↦ A 0 0) hpair
    rw [bivMatrixInner_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, bivMonicOPS_zero, bivMonomialVec_zero_apply, mul_one, mul_one] at h00
    have hint : ∫ z in Ω, bivEval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ h *
        MvPolynomial.X 1 ^ k) z ∂μ = bivMoment μ Ω h k := by
      simpa only [bivPolyInner_def, pow_zero, mul_one, bivEval_one, add_zero] using
        bivPolyInner_X_pow_mul_X_pow μ Ω h k 0 0
    rw [← hint, ← h00]
  · intro m _ hm0
    rw [bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_bivMonicOPS_of_ne hμ hm0,
      Matrix.mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Scalar-entry moment representation
$\omega_{h, k} = (\bm{J}_0^h \bm{J}_1^k)_{(0, 0), (0, 0)}$. -/
theorem bivMoment_eq_pow_bivMonicJacobi_entry (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    bivMoment μ Ω h k =
      ((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k) ⟨0, 0⟩ ⟨0, 0⟩ :=
  bivMoment_eq_pow_bivMonicJacobi_block hμ h k

/-- Coordinate-vector moment representation
$\omega_{h, k} = ((\bm{J}_0^h \bm{J}_1^k) e_{(0, 0)})_{(0, 0)}$. -/
theorem bivMoment_eq_mulSeq_bivUnitCoordVec (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    bivMoment μ Ω h k =
      (((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k).mulSeq bivUnitCoordVec)
        ⟨0, 0⟩ := by
  rw [mulSeq_bivUnitCoordVec, bivMoment_eq_pow_bivMonicJacobi_entry hμ h k]

/-- First-column block sum identity for powers of monic Jacobi matrices:
$((\bm{J}_0^h \bm{J}_1^k)_{0, 0} D^{\mathrm{sum}}_0 +
(\bm{J}_0^h \bm{J}_1^k)_{0, 1} C^{\mathrm{sum}}_1)_{0, 0} = \omega_{h+1, k} + \omega_{h, k+1}$. -/
theorem pow_bivMonicJacobi_block_mul_bivMonicRecurrenceDSum_add_CSum
    (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    (((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k).block 0 0 *
        bivMonicRecurrenceDSum μ Ω 0 +
      ((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k).block 0 1 *
        bivMonicRecurrenceCSum μ Ω 1) 0 0 =
      bivMoment μ Ω (h + 1) k + bivMoment μ Ω h (k + 1) := by
  let M := (bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ k
  have hbSum : (bivMonicJacobi μ Ω 0 + bivMonicJacobi μ Ω 1).IsBandwidthLe 1 :=
    (isBandwidthLe_bivMonicJacobi_one μ Ω 0).add (isBandwidthLe_bivMonicJacobi_one μ Ω 1)
  have hprod : M * (bivMonicJacobi μ Ω 0 + bivMonicJacobi μ Ω 1) =
      (bivMonicJacobi μ Ω 0) ^ (h + 1) * (bivMonicJacobi μ Ω 1) ^ k +
        (bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ (k + 1) := by
    dsimp only [M]
    rw [mul_add, mul_assoc, ← pow_one (bivMonicJacobi μ Ω 0),
      ← bivMonicJacobi_pow_mul_pow_comm hμ 1 k, pow_one, ← mul_assoc, ← pow_succ,
      mul_assoc ((bivMonicJacobi μ Ω 0) ^ h), ← pow_succ]
  have hblk : (M * (bivMonicJacobi μ Ω 0 + bivMonicJacobi μ Ω 1)).block 0 0 =
      M.block 0 0 * bivMonicRecurrenceDSum μ Ω 0 +
        M.block 0 1 * bivMonicRecurrenceCSum μ Ω 1 := by
    rw [Matrix.BlockBanded.block_mul_of_right M hbSum 0 0, Finset.sum_range_succ,
      Finset.sum_range_one, Matrix.BlockBanded.block_add, Matrix.BlockBanded.block_add,
      block_bivMonicJacobi_self, block_bivMonicJacobi_self,
      block_bivMonicJacobi_succ_left, block_bivMonicJacobi_succ_left,
      ← bivMonicRecurrenceDSum_def, ← bivMonicRecurrenceCSum_def]
  calc
    (M.block 0 0 * bivMonicRecurrenceDSum μ Ω 0 +
        M.block 0 1 * bivMonicRecurrenceCSum μ Ω 1) 0 0 =
      ((M * (bivMonicJacobi μ Ω 0 + bivMonicJacobi μ Ω 1)).block 0 0) 0 0 := by
      rw [hblk]
    _ = ((((bivMonicJacobi μ Ω 0) ^ (h + 1) * (bivMonicJacobi μ Ω 1) ^ k).block 0 0) 0 0 +
          (((bivMonicJacobi μ Ω 0) ^ h * (bivMonicJacobi μ Ω 1) ^ (k + 1)).block 0 0) 0 0) := by
      rw [hprod, Matrix.BlockBanded.block_add, Matrix.add_apply]
    _ = bivMoment μ Ω (h + 1) k + bivMoment μ Ω h (k + 1) := by
      rw [← bivMoment_eq_pow_bivMonicJacobi_block hμ (h + 1) k,
        ← bivMoment_eq_pow_bivMonicJacobi_block hμ h (k + 1)]

end Moments

/-! ### Part 4: Uniform Lebesgue Measure Witness on the Unit Square -/

section UnitSquare

/-- The compact unit square $[0, 1] \times [0, 1] \subseteq \mathbb{R} \times \mathbb{R}$. -/
def bivUnitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `MeasureTheory.bivUnitSquare`. -/
theorem bivUnitSquare_def : bivUnitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_bivUnitSquare {z : ℝ × ℝ} :
    z ∈ bivUnitSquare ↔ z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Compactness of `bivUnitSquare`. -/
theorem isCompact_bivUnitSquare : IsCompact bivUnitSquare := isCompact_Icc.prod isCompact_Icc

/-- Borel measurability of `bivUnitSquare`. -/
theorem measurableSet_bivUnitSquare : MeasurableSet bivUnitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma setIntegral_pow_unitInterval (n : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂volume = 1 / ((n : ℝ) + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- Explicit bivariate moments $\omega_{h, k} = \frac{1}{(h + 1)(k + 1)}$ of two-dimensional
Lebesgue measure on `[0, 1] × [0, 1]`. -/
theorem bivMoment_volume_bivUnitSquare (h k : ℕ) :
    bivMoment volume bivUnitSquare h k = 1 / (((h : ℝ) + 1) * ((k : ℝ) + 1)) := by
  rw [bivMoment_def, bivUnitSquare_def, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ ↦ x ^ h) (fun y : ℝ ↦ y ^ k),
    setIntegral_pow_unitInterval h, setIntegral_pow_unitInterval k, one_div_mul_one_div]

/-- Two-dimensional Lebesgue measure on `[0, 1] × [0, 1]` is a normalized positive-definite
bivariate measure. -/
theorem isPosDefBivMeasure_volume_bivUnitSquare :
    IsPosDefBivMeasure volume bivUnitSquare := by
  refine ⟨fun h k ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · exact ((continuous_fst.pow h).mul (continuous_snd.pow k)).continuousOn.integrableOn_compact
      isCompact_bivUnitSquare
  · have h00 := bivMoment_volume_bivUnitSquare 0 0
    rw [bivMoment_def] at h00
    simpa using h00
  · let U : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hU_sub : U ⊆ bivUnitSquare :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hf_cont : Continuous (fun z : ℝ × ℝ ↦ (bivEval p z) ^ 2) := (continuous_bivEval p).pow 2
    have hf_int : IntegrableOn (fun z : ℝ × ℝ ↦ (bivEval p z) ^ 2) bivUnitSquare volume :=
      hf_cont.continuousOn.integrableOn_compact isCompact_bivUnitSquare
    have hf_intU : IntegrableOn (fun z : ℝ × ℝ ↦ (bivEval p z) ^ 2) U volume :=
      hf_int.mono_set hU_sub
    have hne : ∃ z ∈ U, (bivEval p z) ^ 2 ≠ 0 := by
      by_contra! hall
      exact hp (MvPolynomial.eq_zero_of_bivEval_eq_zero_on_isOpen hU_open
        ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num [U]⟩ fun z hz ↦ sq_eq_zero_iff.mp (hall z hz))
    obtain ⟨z₀, hz₀U, hz₀ne⟩ := hne
    have hposU : 0 < ∫ z in U, (bivEval p z) ^ 2 ∂volume := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hf_intU,
        Measure.restrict_apply' hU_open.measurableSet]
      exact (hf_cont.isOpen_support.inter hU_open).measure_pos volume ⟨z₀, hz₀ne, hz₀U⟩
    exact hposU.trans_le (setIntegral_mono_set hf_int
      (ae_of_all _ fun _ ↦ sq_nonneg _) hU_sub.eventuallySubset)

/-- Negative witness: the zero measure is not a positive-definite bivariate measure on
`bivUnitSquare`. -/
theorem not_isPosDefBivMeasure_zero_bivUnitSquare :
    ¬ IsPosDefBivMeasure (0 : Measure (ℝ × ℝ)) bivUnitSquare :=
  not_isPosDefBivMeasure_zero bivUnitSquare

/-- Degree-`1` monic orthogonal polynomial vector $\mathbb{P}_1 = [X_0 - 1/2, \; X_1 - 1/2]^{\top}$
for uniform Lebesgue measure on `[0, 1] × [0, 1]`. -/
theorem bivMonicOPS_volume_bivUnitSquare_one :
    bivMonicOPS volume bivUnitSquare 1 =
      Matrix.of ![![MvPolynomial.X 0 - MvPolynomial.C (1 / 2 : ℝ)],
        ![MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ)]] := by
  have hμ := isPosDefBivMeasure_volume_bivUnitSquare
  rw [bivMonicOPS_eq, Finset.sum_range_one, bivGramMatrix_zero hμ, inv_one, Matrix.mul_one,
    bivMonicOPS_zero]
  ext r c
  rw [Fin.eq_zero c, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, bivConstMatrix_apply,
    bivMatrixInner_bivMonomialVec_apply, bivMonomialVec_zero_apply, mul_one, bivMonomialVec_apply]
  have hhalf : (1 / ((1 : ℝ) + 1)) = 1 / 2 := by norm_num
  fin_cases r <;> simp [bivMoment_volume_bivUnitSquare, hhalf]

/-- Degree-`1` Gram matrix $H_1 = \frac{1}{12} I_2$ for uniform Lebesgue measure on
`[0, 1] × [0, 1]`. -/
theorem bivGramMatrix_volume_bivUnitSquare_one :
    bivGramMatrix volume bivUnitSquare 1 = (1 / 12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hμ := isPosDefBivMeasure_volume_bivUnitSquare
  have hC : MvPolynomial.C (1 / 2 : ℝ) = (1 / 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have hp (a₁ b₁ a₂ b₂ : ℕ) :=
    (bivPolyInner_X_pow_mul_X_pow volume bivUnitSquare a₁ b₁ a₂ b₂).trans
      (bivMoment_volume_bivUnitSquare (a₁ + a₂) (b₁ + b₂))
  have h00 : bivPolyInner volume bivUnitSquare (MvPolynomial.X 0) (MvPolynomial.X 0) = 1 / 3 := by
    simpa using (hp 1 0 1 0).trans (by norm_num)
  have h11 : bivPolyInner volume bivUnitSquare (MvPolynomial.X 1) (MvPolynomial.X 1) = 1 / 3 := by
    simpa using (hp 0 1 0 1).trans (by norm_num)
  have h01 : bivPolyInner volume bivUnitSquare (MvPolynomial.X 0) (MvPolynomial.X 1) = 1 / 4 := by
    simpa using (hp 1 0 0 1).trans (by norm_num)
  have h0c : bivPolyInner volume bivUnitSquare (MvPolynomial.X 0) 1 = 1 / 2 := by
    simpa using (hp 1 0 0 0).trans (by norm_num)
  have h1c : bivPolyInner volume bivUnitSquare (MvPolynomial.X 1) 1 = 1 / 2 := by
    simpa using (hp 0 1 0 0).trans (by norm_num)
  ext r s
  rw [bivGramMatrix_def, bivMatrixInner_apply_eq_sum hμ, Fin.sum_univ_one, Matrix.transpose_apply,
    bivMonicOPS_volume_bivUnitSquare_one]
  fin_cases r <;> fin_cases s <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hC]
    rw [bivPolyInner_sub_left hμ, bivPolyInner_sub_right hμ, bivPolyInner_sub_right hμ,
      bivPolyInner_smul_left, bivPolyInner_smul_right, bivPolyInner_smul_left,
      bivPolyInner_smul_right, bivPolyInner_one_one hμ]
    simp only [bivPolyInner_comm volume bivUnitSquare 1,
      bivPolyInner_comm volume bivUnitSquare (MvPolynomial.X 1) (MvPolynomial.X 0),
      h00, h11, h01, h0c, h1c]
    norm_num

/-- First degree-`1` subdiagonal recurrence matrix $C_{1, 0} = [1/12, \; 0]^{\top}$ for uniform
Lebesgue measure on `[0, 1] × [0, 1]`. -/
theorem bivMonicRecurrenceC_volume_bivUnitSquare_one_zero :
    bivMonicRecurrenceC volume bivUnitSquare 1 0 = Matrix.of ![![(1 / 12 : ℝ)], ![0]] := by
  have hμ := isPosDefBivMeasure_volume_bivUnitSquare
  rw [bivMonicRecurrenceC_succ, bivGramMatrix_volume_bivUnitSquare_one,
    bivGramMatrix_zero hμ, inv_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  ext r c; rw [Fin.eq_zero c]; fin_cases r <;> norm_num [bivShift_zero, bivShift₁_apply]

/-- Second degree-`1` subdiagonal recurrence matrix $C_{1, 1} = [0, \; 1/12]^{\top}$ for uniform
Lebesgue measure on `[0, 1] × [0, 1]`. -/
theorem bivMonicRecurrenceC_volume_bivUnitSquare_one_one :
    bivMonicRecurrenceC volume bivUnitSquare 1 1 = Matrix.of ![![(0 : ℝ)], ![1 / 12]] := by
  have hμ := isPosDefBivMeasure_volume_bivUnitSquare
  rw [bivMonicRecurrenceC_succ, bivGramMatrix_volume_bivUnitSquare_one,
    bivGramMatrix_zero hμ, inv_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  ext r c; rw [Fin.eq_zero c]; fin_cases r <;> norm_num [bivShift_one, bivShift₂_apply]

end UnitSquare

end MeasureTheory
