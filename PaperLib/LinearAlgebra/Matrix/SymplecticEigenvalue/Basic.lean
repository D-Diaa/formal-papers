module

public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Block Matrices, the Symplectic Stiefel Set, and Diagonal Commutants

This module develops foundational matrix infrastructure for symplectic eigenvalues, Williamson's
theorem, and optimization on the symplectic Stiefel manifold over commutative rings and the real
numbers. All results are proved under standard Lean axioms.

1. **Canonical symplectic block matrix (`PaperLib.Matrix.stdSymplecticJ`)**: the $2n \times 2n$
   skew-symmetric block matrix $\begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$ on `l ⊕ l`,
   its relation `stdSymplecticJ l R = -Matrix.J l R = (Matrix.J l R)ᵀ` to Mathlib's `Matrix.J`,
   entrywise and blockwise evaluations, involution and orthogonality identities
   `(stdSymplecticJ l R)ᵀ = -stdSymplecticJ l R` and `stdSymplecticJ l R ^ 2 = -1`, block
   multiplication rules against `Matrix.fromBlocks`, and membership in `Matrix.symplecticGroup`.
2. **Symplectic Stiefel set (`PaperLib.Matrix.symplecticStiefel`)**: the set of rectangular
   matrices $X \in M_{2n \times 2k}(R)$ satisfying $X^\top J_{2n} X = J_{2k}$, identification of
   the square case $k = n$ with `Matrix.symplecticGroup`, closure under compatible matrix
   multiplication and injective doubled column selection, explicit symplectic left inverse
   `PaperLib.Matrix.symplecticLeftInv`, injectivity of `mulVec` and rank inequality
   `Fintype.card k ≤ Fintype.card n` over nontrivial commutative rings, hyperbolic diagonal
   scalings `PaperLib.Matrix.hyperbolicDiag`, doubled block permutation matrices
   `PaperLib.Matrix.symplecticBlockPerm` with diagonal conjugation formulas, and over `ℝ`
   closedness, nonemptiness iff `Fintype.card k ≤ Fintype.card n`, non-compactness, and
   Frobenius/trace unboundedness when `k` is nonempty.
3. **Diagonal commutants and skew-symmetric block-diagonal identities**: vanishing of off-diagonal
   entries of matrices commuting with `Matrix.diagonal r` at distinct diagonal values over integral
   domains (`PaperLib.Matrix.apply_eq_zero_of_commute_diagonal`,
   `PaperLib.Matrix.eq_diagonal_of_commute_diagonal`), an explicit $2 \times 2$ integral sharpness
   counterexample when `r` is not injective, block-matrix skew-symmetry extensions for
   `Matrix.IsSkewSymm`, and block diagonality and paired diagonal equality forced by
   $W \, \mathrm{diag}(r) = \begin{pmatrix} 0 & -\Lambda \\ \Lambda & 0 \end{pmatrix}$ for
   skew-symmetric $W$ (`PaperLib.Matrix.toBlocks₁₂_eq_diagonal_of_isSkewSymm_mul_diagonal`,
   `PaperLib.Matrix.diag_inl_eq_diag_inr_of_isSkewSymm_mul_diagonal`).

## Main definitions

- `PaperLib.Matrix.stdSymplecticJ`: canonical $2n \times 2n$ symplectic block matrix on `l ⊕ l`.
- `PaperLib.Matrix.symplecticStiefel`: rectangular symplectic Stiefel set
  `{X | Xᵀ * J_{2n} * X = J_{2k}}`.
- `PaperLib.Matrix.symplecticLeftInv`: explicit symplectic left inverse
  `-J_{2k} * Xᵀ * J_{2n}`.
- `PaperLib.Matrix.hyperbolicDiag`: hyperbolic diagonal scaling `diag(u, u⁻¹)`.
- `PaperLib.Matrix.symplecticBlockPerm`: doubled block permutation matrix `diag(P_σ, P_σ)`.

## Main results

- `PaperLib.Matrix.stdSymplecticJ_eq_neg_J`, `PaperLib.Matrix.transpose_stdSymplecticJ`,
  `PaperLib.Matrix.stdSymplecticJ_sq`, `PaperLib.Matrix.stdSymplecticJ_mem_symplecticGroup`:
  algebraic identities for the canonical symplectic block matrix.
- `PaperLib.Matrix.mem_symplecticStiefel_iff`,
  `PaperLib.Matrix.fromBlocks_mem_symplecticStiefel_iff`,
  `PaperLib.Matrix.symplecticStiefel_self_eq_symplecticGroup`,
  `PaperLib.Matrix.mul_mem_symplecticStiefel`,
  `PaperLib.Matrix.submatrix_sumMap_mem_symplecticStiefel`: characterization and closure
  properties of the symplectic Stiefel set.
- `PaperLib.Matrix.symplecticLeftInv_mul_self`,
  `PaperLib.Matrix.mulVec_injective_of_mem_symplecticStiefel`,
  `PaperLib.Matrix.card_le_of_mem_symplecticStiefel`,
  `PaperLib.Matrix.nonempty_symplecticStiefel_iff`: left-invertibility and rank bound.
- `PaperLib.Matrix.hyperbolicDiag_mem_symplecticGroup`,
  `PaperLib.Matrix.symplecticBlockPerm_mem_symplecticGroup`,
  `PaperLib.Matrix.transpose_symplecticBlockPerm_mul_fromBlocks_diagonal_mul`: hyperbolic and
  block-permutation symmetries.
- `PaperLib.Matrix.isClosed_symplecticStiefel`,
  `PaperLib.Matrix.isCompact_symplecticStiefel_of_isEmpty`,
  `PaperLib.Matrix.not_isCompact_symplecticStiefel`,
  `PaperLib.Matrix.not_isBounded_symplecticStiefel`: Euclidean topology over `ℝ`.
- `PaperLib.Matrix.apply_eq_zero_of_commute_diagonal`,
  `PaperLib.Matrix.eq_diagonal_of_commute_diagonal`,
  `PaperLib.Matrix.toBlocks₁₂_eq_diagonal_of_isSkewSymm_mul_diagonal`,
  `PaperLib.Matrix.diag_inl_eq_diag_inr_of_isSkewSymm_mul_diagonal`: diagonal commutants and
  skew-symmetric block-diagonal identities.

## References

- M. A. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, Basel, 2006,
  `doi:10.1007/3-7643-7575-2`.
- R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*, Journal of
  Mathematical Physics **56** (2015), 112201, `doi:10.1063/1.4935852`.
- P. Benner and H. Faßbender, *The symplectic eigenvalue problem, the butterfly form, the SR
  algorithm, and the Lanczos method*, Linear Algebra and its Applications **275–276** (1998),
  19–47, `doi:10.1016/s0024-3795(97)10049-0`.

## Tags

symplectic matrix, symplectic Stiefel set, symplectic group, hyperbolic diagonal, commutant
-/

public section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Canonical Symplectic Block Matrix `PaperLib.Matrix.stdSymplecticJ` -/

section SymplecticJDefs

variable (l R : Type*) [DecidableEq l] [Zero R] [One R] [Neg R]

/-- The canonical $2n \times 2n$ symplectic block matrix
$\begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$ indexed by `l ⊕ l`. Note that this is the negative
(and transpose) of Mathlib's `Matrix.J`, which places `-1` in the upper-right block. -/
def stdSymplecticJ : Matrix (l ⊕ l) (l ⊕ l) R :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional block decomposition of `Matrix.stdSymplecticJ`. -/
theorem stdSymplecticJ_def : stdSymplecticJ l R = Matrix.fromBlocks 0 1 (-1) 0 := by rfl

/-- The upper-left `(Sum.inl, Sum.inl)` entry of `Matrix.stdSymplecticJ` vanishes. -/
@[simp, grind =]
theorem stdSymplecticJ_inl_inl (i j : l) :
    stdSymplecticJ l R (Sum.inl i) (Sum.inl j) = 0 := by rfl

/-- The upper-right `(Sum.inl, Sum.inr)` entry of `Matrix.stdSymplecticJ` is Kronecker's delta. -/
@[simp, grind =]
theorem stdSymplecticJ_inl_inr (i j : l) :
    stdSymplecticJ l R (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by rfl

/-- The lower-right `(Sum.inr, Sum.inr)` entry of `Matrix.stdSymplecticJ` vanishes. -/
@[simp, grind =]
theorem stdSymplecticJ_inr_inr (i j : l) :
    stdSymplecticJ l R (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- The upper-left block of `Matrix.stdSymplecticJ` is `0`. -/
@[simp, grind =]
theorem toBlocks₁₁_stdSymplecticJ : (stdSymplecticJ l R).toBlocks₁₁ = 0 := by rfl

/-- The upper-right block of `Matrix.stdSymplecticJ` is `1`. -/
@[simp, grind =]
theorem toBlocks₁₂_stdSymplecticJ : (stdSymplecticJ l R).toBlocks₁₂ = 1 := by rfl

/-- The lower-left block of `Matrix.stdSymplecticJ` is `-1`. -/
@[simp, grind =]
theorem toBlocks₂₁_stdSymplecticJ : (stdSymplecticJ l R).toBlocks₂₁ = -1 := by rfl

/-- The lower-right block of `Matrix.stdSymplecticJ` is `0`. -/
@[simp, grind =]
theorem toBlocks₂₂_stdSymplecticJ : (stdSymplecticJ l R).toBlocks₂₂ = 0 := by rfl

end SymplecticJDefs

section SymplecticJNegZero

variable (l R : Type*) [DecidableEq l] [One R] [NegZeroClass R]

/-- The lower-left `(Sum.inr, Sum.inl)` entry of `Matrix.stdSymplecticJ` is negative Kronecker's
delta. -/
@[simp, grind =]
theorem stdSymplecticJ_inr_inl (i j : l) :
    stdSymplecticJ l R (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := by
  rw [stdSymplecticJ_def, fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

end SymplecticJNegZero

section SymplecticJTranspose

variable (l R : Type*) [DecidableEq l] [AddGroupWithOne R]

/-- `Matrix.stdSymplecticJ` is skew-symmetric: its transpose is its negative. -/
@[simp, grind =]
theorem transpose_stdSymplecticJ : (stdSymplecticJ l R)ᵀ = -stdSymplecticJ l R := by
  simp [stdSymplecticJ_def, fromBlocks_transpose, fromBlocks_neg]

end SymplecticJTranspose

section SymplecticJSubmatrix

variable {k m : Type*} (R : Type*) [DecidableEq k] [DecidableEq m] [Zero R] [One R] [Neg R]

/-- Pulling back `Matrix.stdSymplecticJ` along `Sum.map ι ι` for an injective map `ι : k → m`
recovers `Matrix.stdSymplecticJ k R`. -/
theorem submatrix_sumMap_stdSymplecticJ {ι : k → m} (hι : Function.Injective ι) :
    (stdSymplecticJ m R).submatrix (Sum.map ι ι) (Sum.map ι ι) = stdSymplecticJ k R := by
  ext (i | i) (j | j)
  · rfl
  · simp [stdSymplecticJ_def, Matrix.one_apply, hι.eq_iff]
  · simp [stdSymplecticJ_def, Matrix.one_apply, hι.eq_iff]
  · rfl

end SymplecticJSubmatrix

section SymplecticJRing

variable (l R : Type*) [Fintype l] [DecidableEq l] [Ring R]

/-- Multiplying `Matrix.stdSymplecticJ` by itself yields `-1`. -/
@[simp, grind =]
theorem stdSymplecticJ_mul_stdSymplecticJ :
    stdSymplecticJ l R * stdSymplecticJ l R = -1 := by
  rw [stdSymplecticJ_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, neg_zero]
  rw [← neg_zero, ← fromBlocks_neg, ← fromBlocks_one]

/-- The square of `Matrix.stdSymplecticJ` is `-1`. -/
@[simp, grind =]
theorem stdSymplecticJ_sq : stdSymplecticJ l R ^ 2 = -1 := by
  rw [sq, stdSymplecticJ_mul_stdSymplecticJ]

/-- The columns of `Matrix.stdSymplecticJ` are orthonormal:
`(stdSymplecticJ l R)ᵀ * stdSymplecticJ l R = 1`.
Left untagged to avoid a `simp` normal-form clash with `transpose_stdSymplecticJ`. -/
theorem transpose_stdSymplecticJ_mul_self :
    (stdSymplecticJ l R)ᵀ * stdSymplecticJ l R = 1 := by
  rw [transpose_stdSymplecticJ, Matrix.neg_mul, stdSymplecticJ_mul_stdSymplecticJ, neg_neg]

/-- The rows of `Matrix.stdSymplecticJ` are orthonormal:
`stdSymplecticJ l R * (stdSymplecticJ l R)ᵀ = 1`.
Left untagged to avoid a `simp` normal-form clash with `transpose_stdSymplecticJ`. -/
theorem self_mul_transpose_stdSymplecticJ :
    stdSymplecticJ l R * (stdSymplecticJ l R)ᵀ = 1 := by
  rw [transpose_stdSymplecticJ, Matrix.mul_neg, stdSymplecticJ_mul_stdSymplecticJ, neg_neg]

variable {l R}

/-- Left multiplication of a $2 \times 2$ block matrix by `Matrix.stdSymplecticJ` swaps the block
rows and negates the new lower row. -/
theorem stdSymplecticJ_mul_fromBlocks {m n : Type*}
    (A : Matrix l m R) (B : Matrix l n R) (C : Matrix l m R) (D : Matrix l n R) :
    stdSymplecticJ l R * Matrix.fromBlocks A B C D = Matrix.fromBlocks C D (-A) (-B) := by
  rw [stdSymplecticJ_def, fromBlocks_multiply]
  simp

/-- Right multiplication of a $2 \times 2$ block matrix by `Matrix.stdSymplecticJ` swaps the block
columns and negates the new left column. -/
theorem fromBlocks_mul_stdSymplecticJ {m n : Type*}
    (A : Matrix m l R) (B : Matrix m l R) (C : Matrix n l R) (D : Matrix n l R) :
    Matrix.fromBlocks A B C D * stdSymplecticJ l R = Matrix.fromBlocks (-B) A (-D) C := by
  rw [stdSymplecticJ_def, fromBlocks_multiply]
  simp

end SymplecticJRing

section SymplecticJCommRing

variable (l R : Type*) [DecidableEq l] [CommRing R]

/-- `Matrix.stdSymplecticJ` equals the negative of Mathlib's `Matrix.J`. -/
theorem stdSymplecticJ_eq_neg_J : stdSymplecticJ l R = -Matrix.J l R := by
  simp [stdSymplecticJ_def, Matrix.J, fromBlocks_neg]

/-- Mathlib's `Matrix.J` equals the negative of `Matrix.stdSymplecticJ`. -/
theorem J_eq_neg_stdSymplecticJ : Matrix.J l R = -stdSymplecticJ l R := by
  rw [stdSymplecticJ_eq_neg_J, neg_neg]

/-- `Matrix.stdSymplecticJ` equals the transpose of Mathlib's `Matrix.J`. -/
theorem stdSymplecticJ_eq_transpose_J : stdSymplecticJ l R = (Matrix.J l R)ᵀ := by
  rw [J_transpose, stdSymplecticJ_eq_neg_J]

end SymplecticJCommRing

section SymplecticJGroup

variable (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R]

/-- `Matrix.stdSymplecticJ` belongs to `Matrix.symplecticGroup`. -/
theorem stdSymplecticJ_mem_symplecticGroup :
    stdSymplecticJ l R ∈ Matrix.symplecticGroup l R := by
  rw [stdSymplecticJ_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem l R)

end SymplecticJGroup

/-! ### 2. Symplectic Stiefel Set `Matrix.symplecticStiefel` -/

section SymplecticStiefelBasic

variable (k n R : Type*) [Fintype n] [DecidableEq k] [DecidableEq n] [CommRing R]

/-- The symplectic Stiefel set $\mathrm{Sp}(2k, 2n; R)$ of rectangular matrices
$X \in M_{(n \oplus n) \times (k \oplus k)}(R)$ satisfying $X^\top J_{2n} X = J_{2k}$. -/
def symplecticStiefel : Set (Matrix (n ⊕ n) (k ⊕ k) R) :=
  {X | Xᵀ * stdSymplecticJ n R * X = stdSymplecticJ k R}

/-- Definitional unfolding of `Matrix.symplecticStiefel`. -/
theorem symplecticStiefel_def :
    symplecticStiefel k n R = {X | Xᵀ * stdSymplecticJ n R * X = stdSymplecticJ k R} := by rfl

variable {k n R}

/-- Membership in `Matrix.symplecticStiefel` holds if and only if
`Xᵀ * stdSymplecticJ n R * X = stdSymplecticJ k R`. -/
@[simp, grind =]
theorem mem_symplecticStiefel_iff {X : Matrix (n ⊕ n) (k ⊕ k) R} :
    X ∈ symplecticStiefel k n R ↔ Xᵀ * stdSymplecticJ n R * X = stdSymplecticJ k R := by rfl

/-- Membership in `Matrix.symplecticStiefel` phrased in terms of Mathlib's `Matrix.J`. -/
theorem mem_symplecticStiefel_iff_J {X : Matrix (n ⊕ n) (k ⊕ k) R} :
    X ∈ symplecticStiefel k n R ↔ Xᵀ * Matrix.J n R * X = Matrix.J k R := by
  rw [mem_symplecticStiefel_iff, stdSymplecticJ_eq_neg_J, stdSymplecticJ_eq_neg_J, Matrix.mul_neg,
    Matrix.neg_mul, neg_inj]

/-- Block characterization of membership in `Matrix.symplecticStiefel`: `fromBlocks A B C D`
belongs to `symplecticStiefel k n R` if and only if `Aᵀ * C` and `Bᵀ * D` are symmetric and
`Aᵀ * D - Cᵀ * B = 1`. -/
theorem fromBlocks_mem_symplecticStiefel_iff {A B C D : Matrix n k R} :
    Matrix.fromBlocks A B C D ∈ symplecticStiefel k n R ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 := by
  rw [mem_symplecticStiefel_iff, Matrix.mul_assoc, stdSymplecticJ_mul_fromBlocks,
    fromBlocks_transpose, fromBlocks_multiply, stdSymplecticJ_def, fromBlocks_inj]
  simp only [Matrix.mul_neg, ← sub_eq_add_neg]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h4, h2⟩,
    fun ⟨h1, h4, h2⟩ ↦ ⟨sub_eq_zero.mpr h1, h2, ?_, sub_eq_zero.mpr h4⟩⟩
  have h2t : (Aᵀ * D - Cᵀ * B)ᵀ = 1 := by rw [h2, transpose_one]
  simp only [transpose_sub, transpose_mul, transpose_transpose] at h2t
  rw [← neg_sub (Dᵀ * A) (Bᵀ * C), h2t]

/-- For square matrices ($k = n$), membership in `Matrix.symplecticStiefel` coincides with
membership in `Matrix.symplecticGroup`. -/
theorem mem_symplecticStiefel_self_iff {S : Matrix (n ⊕ n) (n ⊕ n) R} :
    S ∈ symplecticStiefel n n R ↔ S ∈ Matrix.symplecticGroup n R := by
  rw [mem_symplecticStiefel_iff_J, SymplecticGroup.mem_iff']

/-- For $k = n$, `Matrix.symplecticStiefel n n R` equals the underlying set of
`Matrix.symplecticGroup n R`. -/
theorem symplecticStiefel_self_eq_symplecticGroup :
    symplecticStiefel n n R = (Matrix.symplecticGroup n R : Set (Matrix (n ⊕ n) (n ⊕ n) R)) :=
  Set.ext fun _ ↦ mem_symplecticStiefel_self_iff

/-- The identity matrix belongs to `Matrix.symplecticStiefel n n R`. -/
theorem one_mem_symplecticStiefel : (1 : Matrix (n ⊕ n) (n ⊕ n) R) ∈ symplecticStiefel n n R :=
  mem_symplecticStiefel_self_iff.mpr (Submonoid.one_mem _)

/-- `Matrix.stdSymplecticJ n R` belongs to `Matrix.symplecticStiefel n n R`. -/
theorem stdSymplecticJ_mem_symplecticStiefel :
    stdSymplecticJ n R ∈ symplecticStiefel n n R :=
  mem_symplecticStiefel_self_iff.mpr (stdSymplecticJ_mem_symplecticGroup n R)

/-- Selecting doubled columns of a symplectic Stiefel matrix via an injective map `ι : k → m`
yields a symplectic Stiefel matrix in `symplecticStiefel k n R`. -/
theorem submatrix_sumMap_mem_symplecticStiefel {m : Type*} [DecidableEq m] {ι : k → m}
    (hι : Function.Injective ι) {S : Matrix (n ⊕ n) (m ⊕ m) R}
    (hS : S ∈ symplecticStiefel m n R) :
    S.submatrix id (Sum.map ι ι) ∈ symplecticStiefel k n R := by
  rw [mem_symplecticStiefel_iff] at hS ⊢
  have hmul :
      (S.submatrix id (Sum.map ι ι))ᵀ * stdSymplecticJ n R * S.submatrix id (Sum.map ι ι) =
        (Sᵀ * stdSymplecticJ n R * S).submatrix (Sum.map ι ι) (Sum.map ι ι) := by
    ext x y
    simp [Matrix.mul_apply]
  rw [hmul, hS, submatrix_sumMap_stdSymplecticJ R hι]

end SymplecticStiefelBasic

section SymplecticStiefelMul

variable {m k n R : Type*} [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k] [DecidableEq n]
  [CommRing R]

/-- Compatibility of `Matrix.symplecticStiefel` with matrix multiplication: if
`X ∈ symplecticStiefel k n R` and `Y ∈ symplecticStiefel m k R`, then
`X * Y ∈ symplecticStiefel m n R`. -/
theorem mul_mem_symplecticStiefel {X : Matrix (n ⊕ n) (k ⊕ k) R} {Y : Matrix (k ⊕ k) (m ⊕ m) R}
    (hX : X ∈ symplecticStiefel k n R) (hY : Y ∈ symplecticStiefel m k R) :
    X * Y ∈ symplecticStiefel m n R := by
  rw [mem_symplecticStiefel_iff] at hX hY ⊢
  calc
    (X * Y)ᵀ * stdSymplecticJ n R * (X * Y) = Yᵀ * (Xᵀ * stdSymplecticJ n R * X) * Y := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = Yᵀ * stdSymplecticJ k R * Y := by rw [hX]
    _ = stdSymplecticJ m R := hY

/-- The explicit symplectic left inverse $J_{2k}^\top X^\top J_{2n}$ of a matrix
$X \in M_{(n \oplus n) \times (k \oplus k)}(R)$. -/
def symplecticLeftInv (X : Matrix (n ⊕ n) (k ⊕ k) R) : Matrix (k ⊕ k) (n ⊕ n) R :=
  (stdSymplecticJ k R)ᵀ * Xᵀ * stdSymplecticJ n R

/-- Definitional formula for `Matrix.symplecticLeftInv`. -/
theorem symplecticLeftInv_def (X : Matrix (n ⊕ n) (k ⊕ k) R) :
    symplecticLeftInv X = (stdSymplecticJ k R)ᵀ * Xᵀ * stdSymplecticJ n R := by
  rfl

/-- For any `X ∈ symplecticStiefel k n R`, `symplecticLeftInv X` is a left inverse of `X`. -/
theorem symplecticLeftInv_mul_self {X : Matrix (n ⊕ n) (k ⊕ k) R}
    (hX : X ∈ symplecticStiefel k n R) :
    symplecticLeftInv X * X = 1 := by
  calc
    symplecticLeftInv X * X = (stdSymplecticJ k R)ᵀ * (Xᵀ * stdSymplecticJ n R * X) := by
      simp only [symplecticLeftInv_def, Matrix.mul_assoc]
    _ = (stdSymplecticJ k R)ᵀ * stdSymplecticJ k R := by rw [mem_symplecticStiefel_iff.mp hX]
    _ = 1 := transpose_stdSymplecticJ_mul_self k R

/-- For a square symplectic matrix `S ∈ symplecticStiefel n n R`, `symplecticLeftInv S` is also a
right inverse of `S`. -/
theorem self_mul_symplecticLeftInv {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ symplecticStiefel n n R) :
    S * symplecticLeftInv S = 1 :=
  mul_eq_one_comm.mp (symplecticLeftInv_mul_self hS)

/-- Variant of `self_mul_symplecticLeftInv` for `S ∈ Matrix.symplecticGroup n R`. -/
theorem self_mul_symplecticLeftInv_of_mem_symplecticGroup {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ Matrix.symplecticGroup n R) :
    S * symplecticLeftInv S = 1 :=
  self_mul_symplecticLeftInv (mem_symplecticStiefel_self_iff.mpr hS)

/-- For a square symplectic matrix `S ∈ symplecticStiefel n n R`, the matrix
`stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ` is a left inverse of `Sᵀ`. -/
theorem symplecticInvTranspose_mul_transpose {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ symplecticStiefel n n R) :
    (stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ) * Sᵀ = 1 := by
  have htrans : (S * symplecticLeftInv S)ᵀ = 1 := by
    rw [self_mul_symplecticLeftInv hS, transpose_one]
  have hleftT : (symplecticLeftInv S)ᵀ = stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ := by
    rw [symplecticLeftInv_def, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, transpose_stdSymplecticJ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rwa [transpose_mul, hleftT] at htrans

/-- Variant of `symplecticInvTranspose_mul_transpose` for `S ∈ Matrix.symplecticGroup n R`. -/
theorem symplecticInvTranspose_mul_transpose_of_mem_symplecticGroup {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ Matrix.symplecticGroup n R) :
    (stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ) * Sᵀ = 1 :=
  symplecticInvTranspose_mul_transpose (mem_symplecticStiefel_self_iff.mpr hS)

/-- For a square symplectic matrix `S ∈ symplecticStiefel n n R`, the matrix
`stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ` is a right inverse of `Sᵀ`. -/
theorem transpose_mul_symplecticInvTranspose {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ symplecticStiefel n n R) :
    Sᵀ * (stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ) = 1 :=
  mul_eq_one_comm.mp (symplecticInvTranspose_mul_transpose hS)

/-- Variant of `transpose_mul_symplecticInvTranspose` for `S ∈ Matrix.symplecticGroup n R`. -/
theorem transpose_mul_symplecticInvTranspose_of_mem_symplecticGroup {S : Matrix (n ⊕ n) (n ⊕ n) R}
    (hS : S ∈ Matrix.symplecticGroup n R) :
    Sᵀ * (stdSymplecticJ n R * S * (stdSymplecticJ n R)ᵀ) = 1 :=
  transpose_mul_symplecticInvTranspose (mem_symplecticStiefel_self_iff.mpr hS)

/-- Matrix-vector multiplication by any `X ∈ symplecticStiefel k n R` is injective. -/
theorem mulVec_injective_of_mem_symplecticStiefel {X : Matrix (n ⊕ n) (k ⊕ k) R}
    (hX : X ∈ symplecticStiefel k n R) :
    Function.Injective X.mulVec := by
  intro u v huv
  calc
    u = 1 *ᵥ u := (one_mulVec u).symm
    _ = (symplecticLeftInv X * X) *ᵥ u := by rw [symplecticLeftInv_mul_self hX]
    _ = symplecticLeftInv X *ᵥ (X *ᵥ u) := (mulVec_mulVec u (symplecticLeftInv X) X).symm
    _ = symplecticLeftInv X *ᵥ (X *ᵥ v) := by rw [huv]
    _ = (symplecticLeftInv X * X) *ᵥ v := mulVec_mulVec v (symplecticLeftInv X) X
    _ = 1 *ᵥ v := by rw [symplecticLeftInv_mul_self hX]
    _ = v := one_mulVec v

/-- The linear map `X.mulVecLin` associated with any `X ∈ symplecticStiefel k n R` is injective. -/
theorem mulVecLin_injective_of_mem_symplecticStiefel {X : Matrix (n ⊕ n) (k ⊕ k) R}
    (hX : X ∈ symplecticStiefel k n R) :
    Function.Injective X.mulVecLin := by
  simpa only [coe_mulVecLin] using mulVec_injective_of_mem_symplecticStiefel hX

/-- If `Fintype.card k ≤ Fintype.card n`, then `symplecticStiefel k n R` is nonempty over any
commutative ring `R`. -/
theorem nonempty_symplecticStiefel_of_card_le (hkn : Fintype.card k ≤ Fintype.card n) :
    (symplecticStiefel k n R).Nonempty := by
  let ι : k ↪ n :=
    (Fintype.equivFin k).toEmbedding.trans
      ((Fin.castLEEmb hkn).trans (Fintype.equivFin n).symm.toEmbedding)
  exact ⟨(1 : Matrix (n ⊕ n) (n ⊕ n) R).submatrix id (Sum.map ι ι),
    submatrix_sumMap_mem_symplecticStiefel ι.injective one_mem_symplecticStiefel⟩

end SymplecticStiefelMul

section SymplecticStiefelRank

variable {k n R : Type*} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
  [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring `R`, the existence of a matrix
`X ∈ symplecticStiefel k n R` forces `Fintype.card k ≤ Fintype.card n`. -/
theorem card_le_of_mem_symplecticStiefel {X : Matrix (n ⊕ n) (k ⊕ k) R}
    (hX : X ∈ symplecticStiefel k n R) :
    Fintype.card k ≤ Fintype.card n := by
  have hsurj : Function.Surjective (symplecticLeftInv X).mulVecLin := fun v ↦
    ⟨X.mulVecLin v, by
      simp only [coe_mulVecLin, mulVec_mulVec, symplecticLeftInv_mul_self hX, one_mulVec]⟩
  have hcard : Fintype.card (k ⊕ k) ≤ Fintype.card (n ⊕ n) :=
    card_le_of_surjective R (symplecticLeftInv X).mulVecLin hsurj
  simp only [Fintype.card_sum] at hcard
  omega

/-- Over a nontrivial commutative ring `R`, `symplecticStiefel k n R` is nonempty if and only if
`Fintype.card k ≤ Fintype.card n`. -/
theorem nonempty_symplecticStiefel_iff :
    (symplecticStiefel k n R).Nonempty ↔ Fintype.card k ≤ Fintype.card n :=
  ⟨fun ⟨_, hX⟩ ↦ card_le_of_mem_symplecticStiefel hX, nonempty_symplecticStiefel_of_card_le⟩

end SymplecticStiefelRank

/-! #### Hyperbolic diagonal scalings and doubled block permutations -/

section HyperbolicDiagSemiring

variable {k R : Type*} [DecidableEq k] [Semiring R]

/-- The hyperbolic diagonal matrix $\mathrm{diag}(u, u^{-1})$ indexed by `k ⊕ k` associated with a
family of units `u : k → Rˣ`. -/
def hyperbolicDiag (u : k → Rˣ) : Matrix (k ⊕ k) (k ⊕ k) R :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ (u i : R)) 0 0
    (Matrix.diagonal fun i ↦ (((u i)⁻¹ : Rˣ) : R))

/-- Definitional block decomposition of `Matrix.hyperbolicDiag`. -/
theorem hyperbolicDiag_def (u : k → Rˣ) :
    hyperbolicDiag u =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ (u i : R)) 0 0
        (Matrix.diagonal fun i ↦ (((u i)⁻¹ : Rˣ) : R)) := by
  rfl

/-- Evaluating `Matrix.hyperbolicDiag` at `1` gives the identity matrix. -/
@[simp, grind =]
theorem hyperbolicDiag_one : hyperbolicDiag (1 : k → Rˣ) = (1 : Matrix (k ⊕ k) (k ⊕ k) R) := by
  simp [hyperbolicDiag_def]

/-- `Matrix.hyperbolicDiag u` is symmetric. -/
@[simp, grind =]
theorem transpose_hyperbolicDiag (u : k → Rˣ) : (hyperbolicDiag u)ᵀ = hyperbolicDiag u := by
  simp [hyperbolicDiag_def]

end HyperbolicDiagSemiring

section HyperbolicDiagCommRing

variable {k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]

/-- Pointwise multiplication of unit families corresponds to matrix multiplication of
`Matrix.hyperbolicDiag`. -/
@[simp, grind =]
theorem hyperbolicDiag_mul_hyperbolicDiag (u v : k → Rˣ) :
    hyperbolicDiag u * hyperbolicDiag v = hyperbolicDiag (u * v) := by
  rw [hyperbolicDiag_def, hyperbolicDiag_def, hyperbolicDiag_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, diagonal_mul_diagonal,
    Pi.mul_apply, Units.val_mul]
  congr 1
  congr 1
  ext i
  rw [← Units.val_mul, mul_inv]

/-- Every hyperbolic diagonal matrix `hyperbolicDiag u` belongs to `symplecticStiefel k k R`. -/
theorem hyperbolicDiag_mem_symplecticStiefel (u : k → Rˣ) :
    hyperbolicDiag u ∈ symplecticStiefel k k R := by
  rw [hyperbolicDiag_def, fromBlocks_mem_symplecticStiefel_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [diagonal_transpose, diagonal_mul_diagonal, transpose_zero, Matrix.zero_mul, sub_zero]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Every hyperbolic diagonal matrix `hyperbolicDiag u` belongs to `Matrix.symplecticGroup k R`. -/
theorem hyperbolicDiag_mem_symplecticGroup (u : k → Rˣ) :
    hyperbolicDiag u ∈ Matrix.symplecticGroup k R :=
  mem_symplecticStiefel_self_iff.mp (hyperbolicDiag_mem_symplecticStiefel u)

end HyperbolicDiagCommRing

section SymplecticBlockPermDefs

variable {k : Type*} (σ : Equiv.Perm k) (R : Type*) [DecidableEq k] [Zero R] [One R]

/-- The doubled block permutation matrix
$\begin{pmatrix} P_\sigma & 0 \\ 0 & P_\sigma \end{pmatrix}$ on `k ⊕ k`, sending standard basis
vector $e_{\mathrm{inl}\, j}$ to $e_{\mathrm{inl}\, (\sigma j)}$ and $e_{\mathrm{inr}\, j}$ to
$e_{\mathrm{inr}\, (\sigma j)}$. -/
def symplecticBlockPerm : Matrix (k ⊕ k) (k ⊕ k) R :=
  Matrix.submatrix 1 (Sum.map σ.symm σ.symm) id

/-- Definitional formula for `Matrix.symplecticBlockPerm`. -/
theorem symplecticBlockPerm_def :
    symplecticBlockPerm σ R = Matrix.submatrix 1 (Sum.map σ.symm σ.symm) id := by rfl

/-- Block-diagonal decomposition of `Matrix.symplecticBlockPerm`. -/
theorem symplecticBlockPerm_eq_fromBlocks :
    symplecticBlockPerm σ R =
      Matrix.fromBlocks ((1 : Matrix k k R).submatrix σ.symm id) 0 0
        ((1 : Matrix k k R).submatrix σ.symm id) := by
  ext (i | i) (j | j) <;> simp [symplecticBlockPerm_def, Matrix.one_apply]

/-- The doubled block permutation matrix of the identity permutation is `1`. -/
@[simp, grind =]
theorem symplecticBlockPerm_one :
    symplecticBlockPerm (1 : Equiv.Perm k) R = (1 : Matrix (k ⊕ k) (k ⊕ k) R) := by
  ext (i | i) (j | j) <;> rfl

/-- Transposing `Matrix.symplecticBlockPerm σ R` replaces `σ` by `σ⁻¹`. -/
@[simp, grind =]
theorem transpose_symplecticBlockPerm :
    (symplecticBlockPerm σ R)ᵀ = symplecticBlockPerm σ⁻¹ R := by
  ext (i | i) (j | j)
  · simp only [transpose_apply, symplecticBlockPerm_def, submatrix_apply, Sum.map_inl, id_eq,
      Matrix.one_apply, Sum.inl.injEq, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_eq]
    simp only [eq_comm]
  · rfl
  · rfl
  · simp only [transpose_apply, symplecticBlockPerm_def, submatrix_apply, Sum.map_inr, id_eq,
      Matrix.one_apply, Sum.inr.injEq, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_eq]
    simp only [eq_comm]

/-- For a transposition `Equiv.swap α β`, `Matrix.symplecticBlockPerm` is symmetric. -/
theorem symplecticBlockPerm_swap_transpose (α β : k) :
    (symplecticBlockPerm (Equiv.swap α β) R)ᵀ = symplecticBlockPerm (Equiv.swap α β) R := by simp

end SymplecticBlockPermDefs

section SymplecticBlockPermSemiring

variable {k R : Type*} [Fintype k] [DecidableEq k] [Semiring R]

/-- `Matrix.symplecticBlockPerm` is a covariant monoid homomorphism from `Equiv.Perm k` to
`Matrix (k ⊕ k) (k ⊕ k) R`. -/
@[simp, grind =]
theorem symplecticBlockPerm_mul (σ τ : Equiv.Perm k) :
    symplecticBlockPerm σ R * symplecticBlockPerm τ R = symplecticBlockPerm (σ * τ) R := by
  ext (i | i) (j | j) <;>
    simp [symplecticBlockPerm_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Equiv.symm_apply_eq]

/-- Orthogonality of `Matrix.symplecticBlockPerm`: `(P σ)ᵀ * P σ = 1`. Left untagged to avoid a
`simp` normal-form clash with `transpose_symplecticBlockPerm`. -/
theorem transpose_symplecticBlockPerm_mul_self (σ : Equiv.Perm k) :
    (symplecticBlockPerm σ R)ᵀ * symplecticBlockPerm σ R = 1 := by simp

/-- Orthogonality of `Matrix.symplecticBlockPerm`: `P σ * (P σ)ᵀ = 1`. Left untagged to avoid a
`simp` normal-form clash with `transpose_symplecticBlockPerm`. -/
theorem symplecticBlockPerm_mul_transpose_self (σ : Equiv.Perm k) :
    symplecticBlockPerm σ R * (symplecticBlockPerm σ R)ᵀ = 1 := by simp

/-- A swap block permutation matrix is involutive: `P (swap α β) * P (swap α β) = 1`. -/
theorem symplecticBlockPerm_swap_mul_self (α β : k) :
    symplecticBlockPerm (Equiv.swap α β) R * symplecticBlockPerm (Equiv.swap α β) R = 1 := by simp

/-- Conjugating a diagonal matrix `Matrix.diagonal d` on `k ⊕ k` by `symplecticBlockPerm σ R`
permutes its diagonal entries by `d ∘ Sum.map σ σ`. -/
theorem transpose_symplecticBlockPerm_mul_diagonal_mul (σ : Equiv.Perm k) (d : k ⊕ k → R) :
    (symplecticBlockPerm σ R)ᵀ * Matrix.diagonal d * symplecticBlockPerm σ R =
      Matrix.diagonal (d ∘ Sum.map σ σ) := by
  ext x y
  rw [transpose_symplecticBlockPerm, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rcases x with i | i <;> rcases y with j | j
  · rcases eq_or_ne i j with rfl | hij
    · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply, Equiv.symm_apply_eq]
    · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply, Equiv.symm_apply_eq,
        hij]
  · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply]
  · rcases eq_or_ne i j with rfl | hij
    · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply, Equiv.symm_apply_eq]
    · simp [symplecticBlockPerm_def, Fintype.sum_sum_type, Matrix.one_apply, Equiv.symm_apply_eq,
        hij]

/-- Conjugating `Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)` by
`symplecticBlockPerm σ R` reindexes both diagonal blocks via `d₁ ∘ σ` and `d₂ ∘ σ`. -/
theorem transpose_symplecticBlockPerm_mul_fromBlocks_diagonal_mul (σ : Equiv.Perm k)
    (d₁ d₂ : k → R) :
    (symplecticBlockPerm σ R)ᵀ *
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) *
        symplecticBlockPerm σ R =
      Matrix.fromBlocks (Matrix.diagonal (d₁ ∘ σ)) 0 0 (Matrix.diagonal (d₂ ∘ σ)) := by
  rw [fromBlocks_diagonal, transpose_symplecticBlockPerm_mul_diagonal_mul, fromBlocks_diagonal]
  congr 1
  ext (i | i) <;> rfl

end SymplecticBlockPermSemiring

section SymplecticBlockPermCommRing

variable {k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]

/-- `Matrix.symplecticBlockPerm σ R` commutes with `Matrix.stdSymplecticJ k R`. -/
theorem stdSymplecticJ_mul_symplecticBlockPerm (σ : Equiv.Perm k) :
    stdSymplecticJ k R * symplecticBlockPerm σ R =
      symplecticBlockPerm σ R * stdSymplecticJ k R := by
  rw [symplecticBlockPerm_eq_fromBlocks, stdSymplecticJ_mul_fromBlocks,
    fromBlocks_mul_stdSymplecticJ]
  simp

/-- Every doubled block permutation matrix belongs to `Matrix.symplecticStiefel k k R`. -/
theorem symplecticBlockPerm_mem_symplecticStiefel (σ : Equiv.Perm k) :
    symplecticBlockPerm σ R ∈ symplecticStiefel k k R := by
  rw [mem_symplecticStiefel_iff, Matrix.mul_assoc, stdSymplecticJ_mul_symplecticBlockPerm,
    ← Matrix.mul_assoc, transpose_symplecticBlockPerm_mul_self, Matrix.one_mul]

/-- Every doubled block permutation matrix belongs to `Matrix.symplecticGroup k R`. -/
theorem symplecticBlockPerm_mem_symplecticGroup (σ : Equiv.Perm k) :
    symplecticBlockPerm σ R ∈ Matrix.symplecticGroup k R :=
  mem_symplecticStiefel_self_iff.mp (symplecticBlockPerm_mem_symplecticStiefel σ)

end SymplecticBlockPermCommRing

/-! #### Real topology, closedness, and unboundedness of `Matrix.symplecticStiefel` -/

section RealTopology

/-- Over `ℝ`, the symplectic Stiefel set `symplecticStiefel k n ℝ` is closed in the entrywise
matrix topology. -/
theorem isClosed_symplecticStiefel (k n : Type*) [Fintype n] [DecidableEq k] [DecidableEq n] :
    IsClosed (symplecticStiefel k n ℝ) := by
  have hcont : Continuous fun X : Matrix (n ⊕ n) (k ⊕ k) ℝ ↦ Xᵀ * stdSymplecticJ n ℝ * X :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  exact isClosed_eq hcont continuous_const

/-- When `k` is empty, `symplecticStiefel k n ℝ` is compact. -/
theorem isCompact_symplecticStiefel_of_isEmpty (k n : Type*) [Fintype n] [DecidableEq k]
    [DecidableEq n] [IsEmpty k] :
    IsCompact (symplecticStiefel k n ℝ) :=
  Set.subsingleton_of_subsingleton.isCompact

section RealUnbounded

variable {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n] [Nonempty k]

/-- When `k` is nonempty and `Fintype.card k ≤ Fintype.card n`, a fixed coordinate entry on
`symplecticStiefel k n ℝ` takes arbitrarily large real values via hyperbolic scaling. -/
theorem exists_mem_symplecticStiefel_apply_gt (hkn : Fintype.card k ≤ Fintype.card n) :
    ∃ (x : n ⊕ n) (y : k ⊕ k), ∀ M : ℝ, ∃ X ∈ symplecticStiefel k n ℝ, M < X x y := by
  let ι : k ↪ n :=
    (Fintype.equivFin k).toEmbedding.trans
      ((Fin.castLEEmb hkn).trans (Fintype.equivFin n).symm.toEmbedding)
  let i₀ : k := Classical.arbitrary k
  refine ⟨Sum.inl (ι i₀), Sum.inl i₀, fun M ↦ ?_⟩
  let r : ℝ := max M 1 + 1
  have hr_pos : 0 < r := by
    have hle : (1 : ℝ) ≤ max M 1 := le_max_right M 1
    linarith
  let u : k → ℝˣ := fun _ ↦ Units.mk0 r hr_pos.ne'
  let X₀ : Matrix (n ⊕ n) (k ⊕ k) ℝ := (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ).submatrix id (Sum.map ι ι)
  have hX₀ : X₀ ∈ symplecticStiefel k n ℝ :=
    submatrix_sumMap_mem_symplecticStiefel ι.injective one_mem_symplecticStiefel
  refine ⟨X₀ * hyperbolicDiag u,
    mul_mem_symplecticStiefel hX₀ (hyperbolicDiag_mem_symplecticStiefel u), ?_⟩
  have hentry : (X₀ * hyperbolicDiag u) (Sum.inl (ι i₀)) (Sum.inl i₀) = r := by
    simp [X₀, u, hyperbolicDiag_def, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hentry]
  have hleM : M ≤ max M 1 := le_max_left M 1
  linarith

/-- When `k` is nonempty and `Fintype.card k ≤ Fintype.card n`, the squared Frobenius trace
`(Xᵀ * X).trace` is unbounded above on `symplecticStiefel k n ℝ`. -/
theorem exists_mem_symplecticStiefel_trace_transpose_mul_self_gt
    (hkn : Fintype.card k ≤ Fintype.card n) (M : ℝ) :
    ∃ X ∈ symplecticStiefel k n ℝ, M < (Xᵀ * X).trace := by
  obtain ⟨x, y, hxy⟩ := exists_mem_symplecticStiefel_apply_gt (k := k) (n := n) hkn
  obtain ⟨X, hX, hgt⟩ := hxy (max M 0 + 1)
  refine ⟨X, hX, ?_⟩
  have h1 : 1 < X x y := by
    have h0 : (0 : ℝ) ≤ max M 0 := le_max_right M 0
    linarith
  have hM : M < X x y ^ 2 := by
    have hle : M ≤ max M 0 := le_max_left M 0
    nlinarith
  have hterm : X x y ^ 2 ≤ ∑ i : n ⊕ n, ∑ j : k ⊕ k, X i j ^ 2 := by
    have hinner : X x y ^ 2 ≤ ∑ j : k ⊕ k, X x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (X x j)) (Finset.mem_univ y)
    exact hinner.trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (X i j))
        (Finset.mem_univ x))
  have htrace : (Xᵀ * X).trace = ∑ i : n ⊕ n, ∑ j : k ⊕ k, X i j ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  linarith

/-- Over `ℝ`, when `k` is nonempty and `Fintype.card k ≤ Fintype.card n`, the symplectic Stiefel
set `symplecticStiefel k n ℝ` is not compact. -/
theorem not_isCompact_symplecticStiefel (hkn : Fintype.card k ≤ Fintype.card n) :
    ¬ IsCompact (symplecticStiefel k n ℝ) := by
  intro hcomp
  obtain ⟨x, y, hxy⟩ := exists_mem_symplecticStiefel_apply_gt (k := k) (n := n) hkn
  have hcont : Continuous fun X : Matrix (n ⊕ n) (k ⊕ k) ℝ ↦ X x y :=
    (continuous_apply y).comp (continuous_apply x)
  obtain ⟨B, hB⟩ := (hcomp.image hcont).bddAbove
  obtain ⟨X, hX, hgt⟩ := hxy B
  exact hgt.not_ge (hB ⟨X, hX, rfl⟩)

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- When `k` is nonempty and `Fintype.card k ≤ Fintype.card n`, the Frobenius norm on
`symplecticStiefel k n ℝ` takes arbitrarily large values. -/
theorem exists_mem_symplecticStiefel_frobenius_norm_gt (hkn : Fintype.card k ≤ Fintype.card n)
    (M : ℝ) :
    ∃ X ∈ symplecticStiefel k n ℝ, M < ‖X‖ := by
  obtain ⟨x, y, hxy⟩ := exists_mem_symplecticStiefel_apply_gt (k := k) (n := n) hkn
  obtain ⟨X, hX, hgt⟩ := hxy M
  refine ⟨X, hX, hgt.trans_le ?_⟩
  exact (le_abs_self (X x y)).trans (Real.norm_eq_abs (X x y) ▸ norm_apply_le_frobenius_norm X x y)

/-- Under the Frobenius norm bornology, `symplecticStiefel k n ℝ` is unbounded whenever `k` is
nonempty and `Fintype.card k ≤ Fintype.card n`. -/
theorem not_isBounded_symplecticStiefel (hkn : Fintype.card k ≤ Fintype.card n) :
    ¬ Bornology.IsBounded (symplecticStiefel k n ℝ) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  obtain ⟨X, hX, hgt⟩ := exists_mem_symplecticStiefel_frobenius_norm_gt hkn C
  exact hgt.not_ge (hC X hX)

end Frobenius

end RealUnbounded

end RealTopology

/-! ### 3. Diagonal Commutants and Skew-Symmetric Block-Diagonal Identities -/

section SkewSymm

/-- Characterization of `Matrix.IsSkewSymm` as `Aᵀ = -A`. -/
@[simp, grind =]
theorem isSkewSymm_iff {n R : Type*} [Neg R] {A : Matrix n n R} : A.IsSkewSymm ↔ Aᵀ = -A := by rfl

/-- Extracting the transpose identity `Aᵀ = -A` from `h : A.IsSkewSymm`. -/
theorem IsSkewSymm.eq {n R : Type*} [Neg R] {A : Matrix n n R} (h : A.IsSkewSymm) : Aᵀ = -A := h

/-- `Matrix.stdSymplecticJ` is skew-symmetric. -/
theorem isSkewSymm_stdSymplecticJ (l R : Type*) [DecidableEq l] [AddGroupWithOne R] :
    (stdSymplecticJ l R).IsSkewSymm := transpose_stdSymplecticJ l R

/-- Block characterization of skew-symmetry for `Matrix.fromBlocks A B C D`. -/
theorem isSkewSymm_fromBlocks_iff {m n R : Type*} [InvolutiveNeg R]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} :
    (Matrix.fromBlocks A B C D).IsSkewSymm ↔
      A.IsSkewSymm ∧ C = -Bᵀ ∧ B = -Cᵀ ∧ D.IsSkewSymm := by
  rw [isSkewSymm_iff, fromBlocks_transpose, fromBlocks_neg, fromBlocks_inj]
  refine ⟨fun ⟨hA, hCB, hBC, hD⟩ ↦ ⟨hA, ?_, ?_, hD⟩, fun ⟨hA, hCB, hBC, hD⟩ ↦ ⟨hA, ?_, ?_, hD⟩⟩
  · simpa only [transpose_transpose, transpose_neg] using congrArg Matrix.transpose hCB
  · simpa only [transpose_transpose, transpose_neg] using congrArg Matrix.transpose hBC
  · rw [hCB, transpose_neg, transpose_transpose]
  · rw [hBC, transpose_neg, transpose_transpose]

end SkewSymm

section CommuteDiagonal

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, if `A` commutes with `Matrix.diagonal r` and `r i ≠ r j`, then
the `(i, j)` entry of `A` vanishes. -/
theorem apply_eq_zero_of_commute_diagonal {A : Matrix m m R} {r : m → R} {i j : m}
    (hcomm : A * Matrix.diagonal r = Matrix.diagonal r * A) (hr : r i ≠ r j) :
    A i j = 0 := by
  have hentry : (A * Matrix.diagonal r) i j = (Matrix.diagonal r * A) i j := by rw [hcomm]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (r i) (A i j)] at hentry
  have hsub : A i j * (r j - r i) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact hentry
  exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hr.symm)

/-- Over an integral domain `R`, any matrix `A` commuting with `Matrix.diagonal r` for an injective
map `r : m → R` is diagonal (`A = Matrix.diagonal (Matrix.diag A)`). -/
theorem eq_diagonal_of_commute_diagonal {A : Matrix m m R} {r : m → R}
    (hcomm : A * Matrix.diagonal r = Matrix.diagonal r * A) (hr : Function.Injective r) :
    A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [diagonal_apply_ne _ hij]
    exact apply_eq_zero_of_commute_diagonal hcomm (hr.ne hij)

end CommuteDiagonal

/-- Sharpness witness for `Matrix.eq_diagonal_of_commute_diagonal`: the map `![1, 1] : Fin 2 → ℤ`
is not injective, and the elementary non-diagonal matrix $E_{0, 1}$ over `ℤ` commutes with
`Matrix.diagonal ![1, 1]`. -/
theorem exists_not_diagonal_commute_diagonal_of_not_injective :
    ¬ Function.Injective (![1, 1] : Fin 2 → ℤ) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
        A * Matrix.diagonal ![1, 1] = Matrix.diagonal ![1, 1] * A ∧
        A ≠ Matrix.diagonal (Matrix.diag A) := by
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact Fin.zero_ne_one h01
  · let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    have hdiag : Matrix.diagonal (![1, 1] : Fin 2 → ℤ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨A, by rw [hdiag, Matrix.mul_one, Matrix.one_mul], fun hA ↦ ?_⟩
    have h01 : A 0 1 = Matrix.diagonal (Matrix.diag A) 0 1 := by rw [← hA]
    simp [A] at h01

section SkewMulDiagonal

variable {k R : Type*} [Fintype k] [DecidableEq k] [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, if `r` has all entries nonzero and
`W * Matrix.diagonal r = Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0`, then
`W.toBlocks₁₁ = 0`. -/
theorem toBlocks₁₁_eq_zero_of_mul_diagonal {W : Matrix (k ⊕ k) (k ⊕ k) R} {r : k ⊕ k → R}
    {Λ : k → R} (hr : ∀ x : k ⊕ k, r x ≠ 0)
    (hWR : W * Matrix.diagonal r =
      Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0) :
    W.toBlocks₁₁ = 0 := by
  ext i j
  have hentry : (W * Matrix.diagonal r) (Sum.inl i) (Sum.inl j) = 0 := by
    rw [hWR]
    rfl
  rw [Matrix.mul_diagonal] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right (hr (Sum.inl j))

/-- Over an integral domain `R`, if `r` has all entries nonzero and
`W * Matrix.diagonal r = Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0`, then
`W.toBlocks₂₂ = 0`. -/
theorem toBlocks₂₂_eq_zero_of_mul_diagonal {W : Matrix (k ⊕ k) (k ⊕ k) R} {r : k ⊕ k → R}
    {Λ : k → R} (hr : ∀ x : k ⊕ k, r x ≠ 0)
    (hWR : W * Matrix.diagonal r =
      Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0) :
    W.toBlocks₂₂ = 0 := by
  ext i j
  have hentry : (W * Matrix.diagonal r) (Sum.inr i) (Sum.inr j) = 0 := by
    rw [hWR]
    rfl
  rw [Matrix.mul_diagonal] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right (hr (Sum.inr j))

/-- Over an integral domain `R`, if `r` has all entries nonzero and
`W * Matrix.diagonal r = Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0`, then the
upper-right block `W.toBlocks₁₂` is diagonal. -/
theorem toBlocks₁₂_eq_diagonal_of_isSkewSymm_mul_diagonal {W : Matrix (k ⊕ k) (k ⊕ k) R}
    {r : k ⊕ k → R} {Λ : k → R} (hr : ∀ x : k ⊕ k, r x ≠ 0)
    (hWR : W * Matrix.diagonal r =
      Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0) :
    W.toBlocks₁₂ = Matrix.diagonal (Matrix.diag W.toBlocks₁₂) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [diagonal_apply_ne _ hij]
    have hentry : (W * Matrix.diagonal r) (Sum.inl i) (Sum.inr j) = 0 := by
      rw [hWR]
      simp [hij]
    rw [Matrix.mul_diagonal] at hentry
    exact (mul_eq_zero.mp hentry).resolve_right (hr (Sum.inr j))

/-- Over an integral domain `R`, if `W` is skew-symmetric, `r` has all entries nonzero, and
`W * Matrix.diagonal r = Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0`, then
`W.toBlocks₂₁ = -Matrix.diagonal (Matrix.diag W.toBlocks₁₂)`. -/
theorem toBlocks₂₁_eq_neg_diagonal_of_isSkewSymm_mul_diagonal {W : Matrix (k ⊕ k) (k ⊕ k) R}
    {r : k ⊕ k → R} {Λ : k → R} (hW : W.IsSkewSymm) (hr : ∀ x : k ⊕ k, r x ≠ 0)
    (hWR : W * Matrix.diagonal r =
      Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0) :
    W.toBlocks₂₁ = -Matrix.diagonal (Matrix.diag W.toBlocks₁₂) := by
  have h12 := toBlocks₁₂_eq_diagonal_of_isSkewSymm_mul_diagonal hr hWR
  have h21 : W.toBlocks₂₁ = -(W.toBlocks₁₂)ᵀ := by
    ext i j
    exact hW.apply (Sum.inl j) (Sum.inr i)
  rw [h21]
  nth_rw 1 [h12]
  rw [diagonal_transpose]

/-- Over an integral domain `R`, if `W` is skew-symmetric, `Λ` has all entries nonzero, and
`W * Matrix.diagonal r = Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0`, then
`r (Sum.inl j) = r (Sum.inr j)` for every `j : k`. -/
theorem diag_inl_eq_diag_inr_of_isSkewSymm_mul_diagonal {W : Matrix (k ⊕ k) (k ⊕ k) R}
    {r : k ⊕ k → R} {Λ : k → R} (hW : W.IsSkewSymm) (hΛ : ∀ j : k, Λ j ≠ 0)
    (hWR : W * Matrix.diagonal r =
      Matrix.fromBlocks 0 (-Matrix.diagonal Λ) (Matrix.diagonal Λ) 0)
    (j : k) :
    r (Sum.inl j) = r (Sum.inr j) := by
  have h12 : (W * Matrix.diagonal r) (Sum.inl j) (Sum.inr j) = -Λ j := by
    rw [hWR]
    simp
  rw [Matrix.mul_diagonal] at h12
  have h21 : (W * Matrix.diagonal r) (Sum.inr j) (Sum.inl j) = Λ j := by
    rw [hWR]
    simp
  rw [Matrix.mul_diagonal, hW.apply (Sum.inl j) (Sum.inr j), neg_mul] at h21
  have h12_ne : W (Sum.inl j) (Sum.inr j) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h12
    exact neg_ne_zero.mpr (hΛ j) h12.symm
  have heq : W (Sum.inl j) (Sum.inr j) * r (Sum.inl j) =
      W (Sum.inl j) (Sum.inr j) * r (Sum.inr j) := by
    rw [neg_eq_iff_eq_neg.mp h21, h12]
  exact mul_left_cancel₀ h12_ne heq

end SkewMulDiagonal

end PaperLib.Matrix
