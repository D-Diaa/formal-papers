module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Block-Hermitian Schur Complements, Siegel Boundary Descent, and Rational Densities

Algebraic and arithmetic foundations for Fourier--Jacobi expansions of unitary Siegel and Klingen
Eisenstein series along parabolic subgroups stabilizing isotropic subspaces (Shimura 1997, CBMS 93,
Chapter 5, Sections 18--19, and Skinner--Urban 2014, Section 9.1):

1. Fourier--Jacobi block triples `FourierJacobiBlock r s R` over commutative rings, concrete
   ground families (`cuspZeroBlock`, `splitDiagonalBlock`, `klingenBoundaryEmbedding`,
   `unitRankOneJacobiBlock`), module operations, and ring-homomorphism functoriality.
2. Block matrix assembly `toBlockMatrix`, symmetric block extraction `ofSymmetricMatrix`,
   transpose symmetry criteria, and bidegree block transposition `swapBlock`.
3. Schur complements `schurComplement`, unipotent Jacobi upper/lower/clearing factors, symmetric
   Jacobi completion of the square, LDU factorization, and
   `det_toBlockMatrix_eq_mul_schurComplement`.
4. Explicit discriminant parabola evaluation `det_unitRankOneJacobiBlock` (`c - b ^ 2`) on the
   rank-`(1, 1)` rational Jacobi family and non-vacuous degenerate Schur sharpness
   `exists_degenerate_schur_zero_det` at `b = 2, c = 4`.
5. Siegel boundary descent `siegelPhiCoeff` and `parabolicPhiCoeff` on formal Fourier coefficient
   tables, linearity (`siegelPhiCoeff_add`, `siegelPhiCoeff_smul`, `siegelPhiLinearMap`),
   ring-homomorphism naturality (`map_siegelPhiCoeff`), zero-index constant-term evaluation
   (`siegelPhiCoeff_comp_zero`), and parabolic associativity across `Fin r ⊕ Fin s ⊕ Fin t`.
6. Finite-support global rational Fourier densities `globalRationalDensity`, disjoint Euler-product
   multiplicativity (`globalRationalDensity_disjoint_mul`), denominator product divisibility, and
   `p`-adic integrality (`den_dvd_pow_of_local_padic_integral`).

## Main declarations

* `UnitaryShimura.FourierJacobiDensity.FourierJacobiBlock`,
  `UnitaryShimura.FourierJacobiDensity.cuspZeroBlock`,
  `UnitaryShimura.FourierJacobiDensity.splitDiagonalBlock`,
  `UnitaryShimura.FourierJacobiDensity.klingenBoundaryEmbedding`,
  `UnitaryShimura.FourierJacobiDensity.unitRankOneJacobiBlock`,
  `UnitaryShimura.FourierJacobiDensity.toBlockMatrix`,
  `UnitaryShimura.FourierJacobiDensity.schurComplement`.
* `UnitaryShimura.FourierJacobiDensity.toBlockMatrix_eq_jacobiLDU`,
  `UnitaryShimura.FourierJacobiDensity.congruence_toBlockMatrix_eq_jacobiDiagonalCore`,
  `UnitaryShimura.FourierJacobiDensity.det_toBlockMatrix_eq_mul_schurComplement`,
  `UnitaryShimura.FourierJacobiDensity.det_unitRankOneJacobiBlock`,
  `UnitaryShimura.FourierJacobiDensity.exists_degenerate_schur_zero_det`.
* `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff`,
  `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff_add`,
  `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff_smul`,
  `UnitaryShimura.FourierJacobiDensity.map_siegelPhiCoeff`,
  `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff_comp_zero`,
  `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff_parabolic_assoc`,
  `UnitaryShimura.FourierJacobiDensity.siegelPhiCoeff_finSumFin_assoc`.
* `UnitaryShimura.FourierJacobiDensity.globalRationalDensity`,
  `UnitaryShimura.FourierJacobiDensity.globalRationalDensity_empty`,
  `UnitaryShimura.FourierJacobiDensity.globalRationalDensity_disjoint_mul`,
  `UnitaryShimura.FourierJacobiDensity.den_globalRationalDensity_dvd_mul_prod`,
  `UnitaryShimura.FourierJacobiDensity.den_dvd_pow_of_local_padic_integral`.
-/

@[expose] public section

namespace UnitaryShimura.FourierJacobiDensity

open Finset Matrix
open scoped BigOperators Matrix

/-! ### 1. Fourier--Jacobi Block Triples and Concrete Ground Families -/

/-- A Fourier--Jacobi block triple of bidegree `(r, s)` over a commutative ring `R`, consisting of
an `r × r` elliptic/theta block `T₁`, an `r × s` cross-pairing block `β`, and an `s × s` Klingen
block `T₂`. -/
structure FourierJacobiBlock (r s : ℕ) (R : Type*) [CommRing R] where
  /-- Upper-left `r × r` elliptic/theta Fourier block `T₁`. -/
  ellipticBlock : Matrix (Fin r) (Fin r) R
  /-- Upper-right `r × s` Jacobi cross-pairing block `β`. -/
  crossBlock : Matrix (Fin r) (Fin s) R
  /-- Lower-right `s × s` Klingen Fourier block `T₂`. -/
  klingenBlock : Matrix (Fin s) (Fin s) R

/-- Extensionality for `FourierJacobiBlock` across its three component matrix blocks. -/
theorem FourierJacobiBlock.ext {r s : ℕ} {R : Type*} [CommRing R]
    {B₁ B₂ : FourierJacobiBlock r s R}
    (h₁ : B₁.ellipticBlock = B₂.ellipticBlock)
    (hβ : B₁.crossBlock = B₂.crossBlock)
    (h₂ : B₁.klingenBlock = B₂.klingenBlock) :
    B₁ = B₂ := by
  cases B₁
  cases B₂
  simp only [mk.injEq]
  exact ⟨h₁, hβ, h₂⟩

/-- The cuspidal zero Fourier--Jacobi block of bidegree `(r, s)` over `R`, with all three matrix
components equal to `0`. -/
def cuspZeroBlock (r s : ℕ) (R : Type*) [CommRing R] : FourierJacobiBlock r s R where
  ellipticBlock := 0
  crossBlock := 0
  klingenBlock := 0

/-- The split block-diagonal Fourier--Jacobi block with elliptic block `T₁`, vanishing cross-pairing
block `β = 0`, and Klingen block `T₂`. -/
def splitDiagonalBlock {r s : ℕ} {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) (T₂ : Matrix (Fin s) (Fin s) R) :
    FourierJacobiBlock r s R where
  ellipticBlock := T₁
  crossBlock := 0
  klingenBlock := T₂

/-- The Klingen boundary embedding sending a lower-rank `r × r` Fourier index `T₁` to the boundary
Fourier--Jacobi block `(T₁, 0, 0)` of bidegree `(r, s)`. -/
def klingenBoundaryEmbedding {r s : ℕ} {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) : FourierJacobiBlock r s R :=
  splitDiagonalBlock T₁ (0 : Matrix (Fin s) (Fin s) R)

/-- At `T₁ = 0`, `klingenBoundaryEmbedding` coincides with `cuspZeroBlock`. -/
@[scoped simp]
theorem klingenBoundaryEmbedding_zero (r s : ℕ) (R : Type*) [CommRing R] :
    klingenBoundaryEmbedding (s := s) (0 : Matrix (Fin r) (Fin r) R) = cuspZeroBlock r s R :=
  rfl

/-- Injectivity of `klingenBoundaryEmbedding` from `r × r` matrices into bidegree-`(r, s)`
blocks. -/
theorem klingenBoundaryEmbedding_injective (r s : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (klingenBoundaryEmbedding (r := r) (s := s) (R := R)) := by
  intro T₁ T₁' h
  exact congrArg FourierJacobiBlock.ellipticBlock h

/-- The concrete rank-`(1, 1)` rational Jacobi block with unit elliptic entry `T₁ = ((1))`,
cross-pairing entry `β = ((b))`, and Klingen entry `T₂ = ((c))`. -/
def unitRankOneJacobiBlock (b c : ℚ) : FourierJacobiBlock 1 1 ℚ where
  ellipticBlock := ![![1]]
  crossBlock := ![![b]]
  klingenBlock := ![![c]]

/-- Pushforward of a Fourier--Jacobi block along a ring homomorphism `f : R →+* S`. -/
def mapBlock {r s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (B : FourierJacobiBlock r s R) : FourierJacobiBlock r s S where
  ellipticBlock := B.ellipticBlock.map f
  crossBlock := B.crossBlock.map f
  klingenBlock := B.klingenBlock.map f

private lemma mapBlock_splitDiagonalBlock {r s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T₁ : Matrix (Fin r) (Fin r) R) (T₂ : Matrix (Fin s) (Fin s) R) :
    mapBlock f (splitDiagonalBlock T₁ T₂) =
      splitDiagonalBlock (T₁.map f) (T₂.map f) := by
  apply FourierJacobiBlock.ext
  · rfl
  · ext i j
    exact map_zero f
  · rfl

/-- Ring-homomorphism pushforward commutes with `klingenBoundaryEmbedding`. -/
theorem mapBlock_klingenBoundaryEmbedding {r s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T₁ : Matrix (Fin r) (Fin r) R) :
    mapBlock f (klingenBoundaryEmbedding (s := s) T₁) =
      klingenBoundaryEmbedding (s := s) (T₁.map f) := by
  unfold klingenBoundaryEmbedding
  rw [mapBlock_splitDiagonalBlock]
  congr 1
  ext i j
  exact map_zero f

/-! ### 2. Block Matrix Assembly, Symmetry, and Bidegree Swap -/

/-- Assembles a Fourier--Jacobi block `B = (T₁, β, T₂)` into the `(r + s) × (r + s)` block matrix
`[[T₁, β], [βᵀ, T₂]]` indexed by `Fin r ⊕ Fin s`. -/
def toBlockMatrix {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks B.ellipticBlock B.crossBlock B.crossBlock.transpose B.klingenBlock

/-- Extracts the upper-triangular block triple `(M₁₁, M₁₂, M₂₂)` of a block-indexed matrix `M`. -/
def ofSymmetricMatrix {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) : FourierJacobiBlock r s R where
  ellipticBlock := M.toBlocks₁₁
  crossBlock := M.toBlocks₁₂
  klingenBlock := M.toBlocks₂₂

/-- Extracting blocks via `ofSymmetricMatrix` is a left inverse to `toBlockMatrix`. -/
@[scoped simp]
theorem ofSymmetricMatrix_toBlockMatrix {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    ofSymmetricMatrix (toBlockMatrix B) = B := by
  apply FourierJacobiBlock.ext
  · simp only [ofSymmetricMatrix, toBlockMatrix, toBlocks_fromBlocks₁₁]
  · simp only [ofSymmetricMatrix, toBlockMatrix, toBlocks_fromBlocks₁₂]
  · simp only [ofSymmetricMatrix, toBlockMatrix, toBlocks_fromBlocks₂₂]

/-- On any symmetric `(Fin r ⊕ Fin s)`-matrix `M`, `toBlockMatrix (ofSymmetricMatrix M) = M`. -/
theorem toBlockMatrix_ofSymmetricMatrix {r s : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R} (hM : M.IsSymm) :
    toBlockMatrix (ofSymmetricMatrix M) = M := by
  have hblocks :
      (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).IsSymm := by
    rw [fromBlocks_toBlocks]
    exact hM
  have h₁₂ : M.toBlocks₁₂.transpose = M.toBlocks₂₁ :=
    (Matrix.isSymm_fromBlocks_iff.mp hblocks).2.1
  unfold toBlockMatrix ofSymmetricMatrix
  dsimp only
  rw [h₁₂]
  exact Matrix.fromBlocks_toBlocks M

/-- Injectivity of `toBlockMatrix` on `FourierJacobiBlock r s R`. -/
theorem toBlockMatrix_injective (r s : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (toBlockMatrix (r := r) (s := s) (R := R)) := by
  intro B₁ B₂ h
  have h' := congrArg ofSymmetricMatrix h
  rw [ofSymmetricMatrix_toBlockMatrix, ofSymmetricMatrix_toBlockMatrix] at h'
  exact h'

/-- Assembling `cuspZeroBlock` yields the zero `(r + s) × (r + s)` matrix. -/
@[scoped simp]
theorem toBlockMatrix_cuspZeroBlock (r s : ℕ) (R : Type*) [CommRing R] :
    toBlockMatrix (cuspZeroBlock r s R) = 0 := by
  unfold toBlockMatrix cuspZeroBlock
  dsimp only
  rw [transpose_zero, fromBlocks_zero]

/-- Assembling `splitDiagonalBlock T₁ T₂` yields `fromBlocks T₁ 0 0 T₂`. -/
@[scoped simp]
theorem toBlockMatrix_splitDiagonalBlock {r s : ℕ} {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) (T₂ : Matrix (Fin s) (Fin s) R) :
    toBlockMatrix (splitDiagonalBlock T₁ T₂) = Matrix.fromBlocks T₁ 0 0 T₂ := by
  unfold toBlockMatrix splitDiagonalBlock
  dsimp only
  rw [transpose_zero]

/-- Assembling `klingenBoundaryEmbedding T₁` yields the Klingen boundary matrix
`fromBlocks T₁ 0 0 0`. -/
@[scoped simp]
theorem toBlockMatrix_klingenBoundaryEmbedding {r s : ℕ} {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) :
    toBlockMatrix (klingenBoundaryEmbedding (s := s) T₁) = Matrix.fromBlocks T₁ 0 0 0 := by
  unfold klingenBoundaryEmbedding
  exact toBlockMatrix_splitDiagonalBlock T₁ 0

/-- Block matrix assembly commutes with ring-homomorphism pushforward `mapBlock`. -/
theorem mapMatrix_toBlockMatrix {r s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (B : FourierJacobiBlock r s R) :
    f.mapMatrix (toBlockMatrix B) = toBlockMatrix (mapBlock f B) := by
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ => rfl
    | inr j₂ => rfl
  | inr i₂ =>
    cases j with
    | inl j₁ => rfl
    | inr j₂ => rfl

private lemma transpose_toBlockMatrix {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    (toBlockMatrix B).transpose =
      Matrix.fromBlocks B.ellipticBlock.transpose B.crossBlock
        B.crossBlock.transpose B.klingenBlock.transpose := by
  unfold toBlockMatrix
  rw [fromBlocks_transpose, transpose_transpose]

/-- When `B.ellipticBlock` and `B.klingenBlock` are symmetric, `(toBlockMatrix B).transpose` equals
`toBlockMatrix B`. -/
theorem transpose_toBlockMatrix_eq_self {r s : ℕ} {R : Type*} [CommRing R]
    {B : FourierJacobiBlock r s R}
    (h₁ : B.ellipticBlock.IsSymm) (h₂ : B.klingenBlock.IsSymm) :
    (toBlockMatrix B).transpose = toBlockMatrix B := by
  rw [transpose_toBlockMatrix, h₁.eq, h₂.eq]
  rfl

/-- Characterization of symmetry of `toBlockMatrix B`: the off-diagonal blocks `β` and `βᵀ`
automatically match under transposition, so `toBlockMatrix B` is symmetric if and only if both
diagonal blocks `T₁` and `T₂` are symmetric. -/
theorem isSymm_toBlockMatrix_iff {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    (toBlockMatrix B).IsSymm ↔ B.ellipticBlock.IsSymm ∧ B.klingenBlock.IsSymm := by
  unfold toBlockMatrix
  rw [Matrix.isSymm_fromBlocks_iff]
  constructor
  · rintro ⟨h₁, _, _, h₂⟩
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, rfl, transpose_transpose B.crossBlock, h₂⟩

/-- Interchanges the elliptic and Klingen roles of a Fourier--Jacobi block, producing the dual block
`(T₂, βᵀ, T₁)` of bidegree `(s, r)`. -/
def swapBlock {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : FourierJacobiBlock s r R where
  ellipticBlock := B.klingenBlock
  crossBlock := B.crossBlock.transpose
  klingenBlock := B.ellipticBlock

private lemma toBlockMatrix_swapBlock {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    toBlockMatrix (swapBlock B) =
      (toBlockMatrix B).submatrix (Equiv.sumComm (Fin s) (Fin r))
        (Equiv.sumComm (Fin s) (Fin r)) := by
  ext i j
  cases i with
  | inl i₂ =>
    cases j with
    | inl j₂ => rfl
    | inr j₁ => rfl
  | inr i₁ =>
    cases j with
    | inl j₂ => rfl
    | inr j₁ => rfl

/-- Determinant invariance of `toBlockMatrix` under bidegree block swap `swapBlock`. -/
theorem det_toBlockMatrix_swapBlock {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    (toBlockMatrix (swapBlock B)).det = (toBlockMatrix B).det := by
  rw [toBlockMatrix_swapBlock]
  exact Matrix.det_submatrix_equiv_self (Equiv.sumComm (Fin s) (Fin r)) (toBlockMatrix B)

/-! ### 3. Schur Complements, Unipotent Jacobi LDU Decomposition, and Block Determinants -/

/-- The Klingen Schur complement `S(B) = T₂ - βᵀ T₁⁻¹ β` of a Fourier--Jacobi block `B`, defined
uniformly over any commutative ring `R` via Mathlib's nonsingular matrix inverse `T₁⁻¹`. -/
noncomputable def schurComplement {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin s) (Fin s) R :=
  B.klingenBlock - B.crossBlock.transpose * B.ellipticBlock⁻¹ * B.crossBlock

/-- The Schur complement of `cuspZeroBlock` vanishes. -/
@[scoped simp]
theorem schurComplement_cuspZeroBlock (r s : ℕ) (R : Type*) [CommRing R] :
    schurComplement (cuspZeroBlock r s R) = 0 := by
  unfold schurComplement cuspZeroBlock
  dsimp only
  rw [transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- On a `splitDiagonalBlock T₁ T₂` (`β = 0`), the Schur complement equals `T₂` unconditionally. -/
@[scoped simp]
theorem schurComplement_splitDiagonalBlock {r s : ℕ} {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) (T₂ : Matrix (Fin s) (Fin s) R) :
    schurComplement (splitDiagonalBlock T₁ T₂) = T₂ := by
  unfold schurComplement splitDiagonalBlock
  dsimp only
  rw [transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Symmetry of the Schur complement `T₂ - βᵀ T₁⁻¹ β` whenever both `T₁` and `T₂` are symmetric. -/
theorem isSymm_schurComplement {r s : ℕ} {R : Type*} [CommRing R]
    {B : FourierJacobiBlock r s R}
    (h₁ : B.ellipticBlock.IsSymm) (h₂ : B.klingenBlock.IsSymm) :
    (schurComplement B).IsSymm := by
  rw [Matrix.IsSymm]
  unfold schurComplement
  rw [transpose_sub, h₂.eq]
  congr 1
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.transpose_nonsing_inv, h₁.eq,
    Matrix.mul_assoc]

private lemma mapMatrix_nonsing_inv_of_isUnit_det {n : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R)
    (hA : IsUnit A.det) :
    f.mapMatrix A⁻¹ = (f.mapMatrix A)⁻¹ := by
  have hdet_map : IsUnit (f.mapMatrix A).det := by
    rw [← RingHom.map_det]
    exact hA.map f
  have hmul : f.mapMatrix A * f.mapMatrix A⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv A hA, map_one]
  calc
    f.mapMatrix A⁻¹ = 1 * f.mapMatrix A⁻¹ := by
      rw [Matrix.one_mul]
    _ = ((f.mapMatrix A)⁻¹ * f.mapMatrix A) * f.mapMatrix A⁻¹ := by
      rw [Matrix.nonsing_inv_mul (f.mapMatrix A) hdet_map]
    _ = (f.mapMatrix A)⁻¹ * (f.mapMatrix A * f.mapMatrix A⁻¹) := by
      rw [Matrix.mul_assoc]
    _ = (f.mapMatrix A)⁻¹ := by
      rw [hmul, Matrix.mul_one]

/-- Whenever `det T₁` is a unit in `R`, ring-homomorphism pushforward commutes with forming the
Schur complement. -/
theorem mapMatrix_schurComplement {r s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det) :
    f.mapMatrix (schurComplement B) = schurComplement (mapBlock f B) := by
  have hinv : B.ellipticBlock⁻¹.map f = (B.ellipticBlock.map f)⁻¹ := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply]
    exact mapMatrix_nonsing_inv_of_isUnit_det f B.ellipticBlock h
  ext i j
  simp only [RingHom.mapMatrix_apply, schurComplement, mapBlock, Matrix.map_apply,
    Matrix.sub_apply, Matrix.mul_apply, transpose_apply, map_sub, map_sum, map_mul, ← hinv]

/-- Lower-triangular unipotent Jacobi block factor `[[I_r, 0], [βᵀ T₁⁻¹, I_s]]`. -/
noncomputable def jacobiLowerUnipotent {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks 1 0 (B.crossBlock.transpose * B.ellipticBlock⁻¹) 1

/-- Upper-triangular unipotent Jacobi block factor `[[I_r, T₁⁻¹ β], [0, I_s]]`. -/
noncomputable def jacobiUpperUnipotent {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks 1 (B.ellipticBlock⁻¹ * B.crossBlock) 0 1

/-- Right-clearing upper-triangular unipotent Jacobi block factor `[[I_r, -T₁⁻¹ β], [0, I_s]]`,
inverse to `jacobiUpperUnipotent B`. -/
noncomputable def jacobiClearingUnipotent {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks 1 (-(B.ellipticBlock⁻¹ * B.crossBlock)) 0 1

/-- Block-diagonal Jacobi core `[[T₁, 0], [0, S(B)]]` pairing the elliptic block with its Schur
complement. -/
noncomputable def jacobiDiagonalCore {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks B.ellipticBlock 0 0 (schurComplement B)

private lemma jacobiClearingUnipotent_mul_upper {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    jacobiClearingUnipotent B * jacobiUpperUnipotent B = 1 := by
  unfold jacobiUpperUnipotent jacobiClearingUnipotent
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, add_neg_cancel, fromBlocks_one]

private lemma det_jacobiClearingUnipotent {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) :
    (jacobiClearingUnipotent B).det = 1 := by
  unfold jacobiClearingUnipotent
  rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

/-- Right-multiplying `toBlockMatrix B` by the unit-determinant upper-triangular unipotent matrix
`jacobiClearingUnipotent B` clears the upper-right cross-pairing block to `0` and replaces `T₂` by
`schurComplement B`. -/
theorem toBlockMatrix_mul_jacobiClearingUnipotent {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det) :
    toBlockMatrix B * jacobiClearingUnipotent B =
      Matrix.fromBlocks B.ellipticBlock 0 B.crossBlock.transpose (schurComplement B) := by
  have hclear₁₂ : B.ellipticBlock * (-(B.ellipticBlock⁻¹ * B.crossBlock)) + B.crossBlock = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B.ellipticBlock h,
      Matrix.one_mul, neg_add_cancel]
  have hclear₂₂ :
      B.crossBlock.transpose * (-(B.ellipticBlock⁻¹ * B.crossBlock)) + B.klingenBlock =
        schurComplement B := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_eq_sub]
    rfl
  unfold toBlockMatrix jacobiClearingUnipotent
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  rw [hclear₁₂, hclear₂₂]

/-- Jacobi unipotent LDU block factorization: whenever `det T₁` is a unit in `R`, `toBlockMatrix B`
factors as `jacobiLowerUnipotent B * jacobiDiagonalCore B * jacobiUpperUnipotent B`. -/
theorem toBlockMatrix_eq_jacobiLDU {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det) :
    toBlockMatrix B =
      jacobiLowerUnipotent B * jacobiDiagonalCore B * jacobiUpperUnipotent B := by
  calc
    toBlockMatrix B = (toBlockMatrix B * jacobiClearingUnipotent B) * jacobiUpperUnipotent B := by
      rw [Matrix.mul_assoc, jacobiClearingUnipotent_mul_upper, Matrix.mul_one]
    _ = (jacobiLowerUnipotent B * jacobiDiagonalCore B) * jacobiUpperUnipotent B := by
      congr 1
      rw [toBlockMatrix_mul_jacobiClearingUnipotent B h]
      unfold jacobiLowerUnipotent jacobiDiagonalCore
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B.ellipticBlock h, Matrix.mul_one]

/-- Symmetric Jacobi completion of the square: when `T₁` is symmetric and `det T₁` is a unit,
two-sided congruence by `jacobiClearingUnipotent B` diagonalizes `toBlockMatrix B` to
`jacobiDiagonalCore B`. -/
theorem congruence_toBlockMatrix_eq_jacobiDiagonalCore {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det)
    (hsymm : B.ellipticBlock.IsSymm) :
    (jacobiClearingUnipotent B).transpose * toBlockMatrix B * jacobiClearingUnipotent B =
      jacobiDiagonalCore B := by
  have htr :
      (jacobiClearingUnipotent B).transpose =
        Matrix.fromBlocks 1 0 (-(B.crossBlock.transpose * B.ellipticBlock⁻¹)) 1 := by
    unfold jacobiClearingUnipotent
    rw [fromBlocks_transpose, transpose_one, transpose_one, transpose_zero, transpose_neg,
      transpose_mul, Matrix.transpose_nonsing_inv, hsymm.eq]
  have hclear₂₁ :
      -(B.crossBlock.transpose * B.ellipticBlock⁻¹) * B.ellipticBlock + B.crossBlock.transpose =
        0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul B.ellipticBlock h, Matrix.mul_one,
      neg_add_cancel]
  rw [Matrix.mul_assoc, toBlockMatrix_mul_jacobiClearingUnipotent B h, htr]
  unfold jacobiDiagonalCore
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [hclear₂₁]

/-- Jacobi--Schur block determinant factorization: whenever `det T₁` is a unit in `R`, the
determinant of `toBlockMatrix B` factors as `(det T₁) * det (schurComplement B)`. -/
theorem det_toBlockMatrix_eq_mul_schurComplement {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det) :
    (toBlockMatrix B).det = B.ellipticBlock.det * (schurComplement B).det := by
  have hclear := congrArg Matrix.det (toBlockMatrix_mul_jacobiClearingUnipotent B h)
  rw [det_mul, det_jacobiClearingUnipotent, mul_one, det_fromBlocks_zero₁₂] at hclear
  exact hclear

/-- Whenever `det T₁` is a unit in `R`, the assembled Fourier--Jacobi matrix `toBlockMatrix B` has
unit determinant if and only if its Klingen Schur complement `schurComplement B` has unit
determinant. -/
theorem isUnit_det_toBlockMatrix_iff {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det) :
    IsUnit (toBlockMatrix B).det ↔ IsUnit (schurComplement B).det := by
  rw [det_toBlockMatrix_eq_mul_schurComplement B h]
  constructor
  · intro hmul
    exact isUnit_of_mul_isUnit_right hmul
  · intro hS
    exact h.mul hS

/-- Unconditional Fourier--Jacobi quadratic expansion: for any `B : FourierJacobiBlock r s R` and
vectors `x : Fin r → R`, `y : Fin s → R`, `Sum.elim x y ⬝ᵥ (toBlockMatrix B *ᵥ Sum.elim x y)`
expands as `x ⬝ᵥ (T₁ *ᵥ x) + 2 * (x ⬝ᵥ (β *ᵥ y)) + y ⬝ᵥ (T₂ *ᵥ y)`. -/
theorem dotProduct_toBlockMatrix_mulVec {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (x : Fin r → R) (y : Fin s → R) :
    dotProduct (Sum.elim x y) ((toBlockMatrix B) *ᵥ Sum.elim x y) =
      dotProduct x (B.ellipticBlock *ᵥ x) + 2 * dotProduct x (B.crossBlock *ᵥ y) +
      dotProduct y (B.klingenBlock *ᵥ y) := by
  have hsplit :
      dotProduct (Sum.elim x y) ((toBlockMatrix B) *ᵥ Sum.elim x y) =
        (dotProduct x (B.ellipticBlock *ᵥ x) + dotProduct x (B.crossBlock *ᵥ y)) +
        (dotProduct y (B.crossBlock.transpose *ᵥ x) + dotProduct y (B.klingenBlock *ᵥ y)) := by
    unfold toBlockMatrix
    rw [fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    have hsum :
        ∀ (u₁ u₂ : Fin r → R) (v₁ v₂ : Fin s → R),
          dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) =
            dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
      intro u₁ u₂ v₁ v₂
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsum, dotProduct_add, dotProduct_add]
  rw [hsplit, Matrix.dotProduct_transpose_mulVec B.crossBlock y x]
  ring

/-- Quadratic Jacobi completion of the square: when `T₁` is symmetric and `det T₁` is a unit,
evaluating the block quadratic form `v ⬝ᵥ (toBlockMatrix B *ᵥ v)` on `v = Sum.elim x y` splits into
the shifted elliptic theta form at `x + (T₁⁻¹ * β) *ᵥ y` plus the Klingen Schur form at `y`. -/
theorem dotProduct_toBlockMatrix_mulVec_eq_jacobiSquare {r s : ℕ} {R : Type*} [CommRing R]
    (B : FourierJacobiBlock r s R) (h : IsUnit B.ellipticBlock.det)
    (hsymm : B.ellipticBlock.IsSymm) (x : Fin r → R) (y : Fin s → R) :
    dotProduct (Sum.elim x y) ((toBlockMatrix B) *ᵥ Sum.elim x y) =
      dotProduct (x + (B.ellipticBlock⁻¹ * B.crossBlock) *ᵥ y)
        (B.ellipticBlock *ᵥ (x + (B.ellipticBlock⁻¹ * B.crossBlock) *ᵥ y)) +
      dotProduct y ((schurComplement B) *ᵥ y) := by
  let x' : Fin r → R := x + (B.ellipticBlock⁻¹ * B.crossBlock) *ᵥ y
  let u : Fin r ⊕ Fin s → R := Sum.elim x' y
  have hu : (jacobiClearingUnipotent B) *ᵥ u = Sum.elim x y := by
    unfold jacobiClearingUnipotent
    rw [fromBlocks_mulVec]
    simp only [u, x', Function.comp_def, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec,
      neg_mulVec, zero_add, add_neg_cancel_right]
  rw [← hu, mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← Matrix.mul_assoc,
    congruence_toBlockMatrix_eq_jacobiDiagonalCore B h hsymm, ← dotProduct_mulVec]
  unfold jacobiDiagonalCore
  rw [fromBlocks_mulVec]
  simp only [u, x', Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero,
    zero_add, dotProduct, Fintype.sum_sum_type]

/-! ### 4. Rank-`(1, 1)` Rational Jacobi Family and Degenerate Schur Sharpness -/

private lemma ellipticBlock_unitRankOne_eq_one (b c : ℚ) :
    (unitRankOneJacobiBlock b c).ellipticBlock = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private lemma isUnit_det_ellipticBlock_unitRankOne (b c : ℚ) :
    IsUnit (unitRankOneJacobiBlock b c).ellipticBlock.det := by
  rw [ellipticBlock_unitRankOne_eq_one, det_one]
  exact isUnit_one

private lemma isSymm_fin_one_matrix {R : Type*} (M : Matrix (Fin 1) (Fin 1) R) :
    M.IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- Every rank-`(1, 1)` rational Jacobi block `unitRankOneJacobiBlock b c` assembles into a
symmetric `(Fin 1 ⊕ Fin 1)` block matrix. -/
theorem isSymm_toBlockMatrix_unitRankOneJacobiBlock (b c : ℚ) :
    (toBlockMatrix (unitRankOneJacobiBlock b c)).IsSymm := by
  rw [isSymm_toBlockMatrix_iff]
  exact ⟨isSymm_fin_one_matrix _, isSymm_fin_one_matrix _⟩

/-- Explicit `1 × 1` matrix evaluation of the Schur complement of `unitRankOneJacobiBlock b c`. -/
theorem schurComplement_unitRankOneJacobiBlock (b c : ℚ) :
    schurComplement (unitRankOneJacobiBlock b c) = Matrix.of ![![c - b ^ 2]] := by
  have hdet1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℚ).det := by
    rw [det_one]
    exact isUnit_one
  have hinv : (unitRankOneJacobiBlock b c).ellipticBlock⁻¹ = 1 := by
    rw [ellipticBlock_unitRankOne_eq_one]
    have hmul := Matrix.mul_nonsing_inv (1 : Matrix (Fin 1) (Fin 1) ℚ) hdet1
    rw [Matrix.one_mul] at hmul
    exact hmul
  unfold schurComplement
  rw [hinv, Matrix.mul_one]
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi
  subst hj
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, transpose_apply]
  simp only [unitRankOneJacobiBlock, Matrix.of_apply, cons_val_zero]
  ring

private lemma det_schurComplement_unitRankOneJacobiBlock (b c : ℚ) :
    (schurComplement (unitRankOneJacobiBlock b c)).det = c - b ^ 2 := by
  rw [schurComplement_unitRankOneJacobiBlock]
  exact Matrix.det_fin_one (Matrix.of ![![c - b ^ 2]])

/-- Explicit block determinant of `unitRankOneJacobiBlock b c`:
`det (toBlockMatrix (unitRankOneJacobiBlock b c)) = c - b ^ 2`. -/
theorem det_unitRankOneJacobiBlock (b c : ℚ) :
    (toBlockMatrix (unitRankOneJacobiBlock b c)).det = c - b ^ 2 := by
  rw [det_toBlockMatrix_eq_mul_schurComplement (unitRankOneJacobiBlock b c)
    (isUnit_det_ellipticBlock_unitRankOne b c)]
  rw [ellipticBlock_unitRankOne_eq_one, det_one, one_mul]
  exact det_schurComplement_unitRankOneJacobiBlock b c

/-- Vanishing criterion for the determinant of `unitRankOneJacobiBlock b c` along the Jacobi
discriminant parabola `c = b ^ 2`. -/
theorem det_unitRankOneJacobiBlock_eq_zero_iff (b c : ℚ) :
    (toBlockMatrix (unitRankOneJacobiBlock b c)).det = 0 ↔ c = b ^ 2 := by
  rw [det_unitRankOneJacobiBlock, sub_eq_zero]

/-- General parabola family sharpness: for any nonzero `b : ℚ`, the rank-`(1, 1)` Jacobi block
`unitRankOneJacobiBlock b (b ^ 2)` has all three component blocks nonzero and unit elliptic
determinant, yet its Schur complement and assembled block determinant both vanish. -/
theorem degenerate_unitRankOneJacobiBlock_of_ne_zero {b : ℚ} (hb : b ≠ 0) :
    (unitRankOneJacobiBlock b (b ^ 2)).ellipticBlock ≠ 0 ∧
      (unitRankOneJacobiBlock b (b ^ 2)).crossBlock ≠ 0 ∧
      (unitRankOneJacobiBlock b (b ^ 2)).klingenBlock ≠ 0 ∧
      IsUnit (unitRankOneJacobiBlock b (b ^ 2)).ellipticBlock.det ∧
      schurComplement (unitRankOneJacobiBlock b (b ^ 2)) = 0 ∧
      (toBlockMatrix (unitRankOneJacobiBlock b (b ^ 2))).det = 0 := by
  refine ⟨?_, ?_, ?_, isUnit_det_ellipticBlock_unitRankOne b (b ^ 2), ?_, ?_⟩
  · intro h₁
    have h00 := congrFun (congrFun h₁ 0) 0
    simp only [unitRankOneJacobiBlock, Fin.isValue, cons_val_zero, Matrix.zero_apply,
      one_ne_zero] at h00
  · intro hβ
    have h00 := congrFun (congrFun hβ 0) 0
    simp only [unitRankOneJacobiBlock, Fin.isValue, cons_val_zero, Matrix.zero_apply] at h00
    exact hb h00
  · intro h₂
    have h00 := congrFun (congrFun h₂ 0) 0
    simp only [unitRankOneJacobiBlock, Fin.isValue, cons_val_zero, Matrix.zero_apply] at h00
    exact pow_ne_zero 2 hb h00
  · rw [schurComplement_unitRankOneJacobiBlock, sub_self]
    ext i j
    fin_cases i
    fin_cases j
    rfl
  · rw [det_unitRankOneJacobiBlock, sub_self]

/-- Concrete sharpness witness (`b = 2, c = 4`) demonstrating that nonvanishing of `T₁`, `β`, `T₂`
and invertibility of `T₁` do not prevent degeneracy of the Schur complement or vanishing of
`det (toBlockMatrix B)`. -/
theorem exists_degenerate_schur_zero_det :
    ∃ B : FourierJacobiBlock 1 1 ℚ,
      B.ellipticBlock ≠ 0 ∧
      B.crossBlock ≠ 0 ∧
      B.klingenBlock ≠ 0 ∧
      IsUnit B.ellipticBlock.det ∧
      schurComplement B = 0 ∧
      (toBlockMatrix B).det = 0 := by
  refine ⟨unitRankOneJacobiBlock 2 4, ?_⟩
  have h24 : (4 : ℚ) = (2 : ℚ) ^ 2 := by
    norm_num
  rw [h24]
  have h2 : (2 : ℚ) ≠ 0 := by
    norm_num
  exact degenerate_unitRankOneJacobiBlock_of_ne_zero h2

/-! ### 5. Siegel Boundary Operator `Φ` on Formal Fourier Coefficient Tables -/

/-- The Siegel boundary descent operator `Φ` sending a formal Fourier coefficient table
`c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A` on bidegree `(r, s)` to its lower-rank boundary
table `T₁ ↦ c (fromBlocks T₁ 0 0 0)` on `Matrix (Fin r) (Fin r) R`. -/
def siegelPhiCoeff (r s : ℕ) {R A : Type*} [CommRing R]
    (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) : A :=
  c (Matrix.fromBlocks T₁ 0 0 0)

/-- `siegelPhiCoeff` evaluates `c` at `toBlockMatrix (klingenBoundaryEmbedding T₁)`. -/
theorem siegelPhiCoeff_eq_eval_klingenBoundaryEmbedding (r s : ℕ) {R A : Type*}
    [CommRing R]
    (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    siegelPhiCoeff r s c T₁ = c (toBlockMatrix (klingenBoundaryEmbedding (s := s) T₁)) := by
  rw [toBlockMatrix_klingenBoundaryEmbedding]
  rfl

/-- Additivity of the Siegel boundary operator `siegelPhiCoeff` on formal Fourier tables. -/
theorem siegelPhiCoeff_add (r s : ℕ) {R A : Type*} [CommRing R] [AddCommMonoid A]
    (c₁ c₂ : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A) :
    siegelPhiCoeff r s (c₁ + c₂) = siegelPhiCoeff r s c₁ + siegelPhiCoeff r s c₂ := by
  ext T₁
  rfl

/-- Finite-sum linearity of `siegelPhiCoeff` over an arbitrary indexing `Finset`. -/
theorem siegelPhiCoeff_sum (r s : ℕ) {ι R A : Type*} [CommRing R] [AddCommMonoid A]
    (I : Finset ι) (f : ι → Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    siegelPhiCoeff r s (∑ i ∈ I, f i) T₁ = ∑ i ∈ I, siegelPhiCoeff r s (f i) T₁ := by
  unfold siegelPhiCoeff
  exact Finset.sum_apply _ I f

/-- Scalar-multiplication compatibility of the Siegel boundary operator `siegelPhiCoeff`. -/
theorem siegelPhiCoeff_smul (r s : ℕ) {R M A : Type*} [CommRing R] [Monoid M]
    [AddCommMonoid A] [DistribMulAction M A]
    (m : M) (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A) :
    siegelPhiCoeff r s (m • c) = m • siegelPhiCoeff r s c := by
  ext T₁
  rfl

/-- Bundled `S`-linear map packaging the Siegel boundary descent `siegelPhiCoeff` on `A`-valued
formal Fourier tables for any `S`-module `A`. -/
def siegelPhiLinearMap (r s : ℕ) (R S A : Type*) [CommRing R] [Semiring S]
    [AddCommMonoid A] [Module S A] :
    (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A) →ₗ[S] (Matrix (Fin r) (Fin r) R → A) where
  toFun := siegelPhiCoeff r s
  map_add' := siegelPhiCoeff_add r s
  map_smul' m c := siegelPhiCoeff_smul r s m c

/-- Evaluating `siegelPhiLinearMap` recovers `siegelPhiCoeff`. -/
@[scoped simp]
theorem siegelPhiLinearMap_apply (r s : ℕ) (R S A : Type*) [CommRing R] [Semiring S]
    [AddCommMonoid A] [Module S A]
    (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    siegelPhiLinearMap r s R S A c T₁ = siegelPhiCoeff r s c T₁ :=
  rfl

/-- Ring-homomorphism naturality of `siegelPhiCoeff`: post-composing a formal Fourier table with
`f : A →+* A'` commutes with Siegel `Φ`-descent. -/
theorem map_siegelPhiCoeff (r s : ℕ) {R A A' : Type*} [CommRing R] [Semiring A] [Semiring A']
    (f : A →+* A') (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    f (siegelPhiCoeff r s c T₁) = siegelPhiCoeff r s (f ∘ c) T₁ :=
  rfl

/-- Evaluating the Siegel boundary table `siegelPhiCoeff r s c` at `T₁ = 0` recovers the scalar
constant term `c 0`. -/
@[scoped simp]
theorem siegelPhiCoeff_comp_zero (r s : ℕ) {R A : Type*} [CommRing R]
    (c : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A) :
    siegelPhiCoeff r s c 0 = c 0 := by
  unfold siegelPhiCoeff
  rw [fromBlocks_zero]

/-- Surjectivity of `siegelPhiCoeff r s`: every lower-rank formal Fourier table `d` admits a
canonical zero-mode Klingen lift `M ↦ d M.toBlocks₁₁`. -/
theorem siegelPhiCoeff_surjective (r s : ℕ) (R A : Type*) [CommRing R] :
    Function.Surjective
      (siegelPhiCoeff r s :
        (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R → A) → Matrix (Fin r) (Fin r) R → A) := by
  intro d
  refine ⟨fun M => d M.toBlocks₁₁, ?_⟩
  ext T₁
  unfold siegelPhiCoeff
  dsimp only
  rw [toBlocks_fromBlocks₁₁]

/-- General index-type parabolic boundary operator `Φ` sending `c : Matrix (m ⊕ n) (m ⊕ n) R → A`
to `T₁ ↦ c (fromBlocks T₁ 0 0 0)`, enabling coordinate-free associativity across arbitrary Levi
flags. -/
def parabolicPhiCoeff {m n : Type*} {R A : Type*} [CommRing R]
    (c : Matrix (m ⊕ n) (m ⊕ n) R → A) (T₁ : Matrix m m R) : A :=
  c (Matrix.fromBlocks T₁ 0 0 0)

private lemma submatrix_sumAssoc_fromBlocks_boundary {m n p : Type*} {R : Type*} [CommRing R]
    (T₁ : Matrix m m R) :
    (Matrix.fromBlocks (Matrix.fromBlocks T₁ (0 : Matrix m n R) 0 0)
        (0 : Matrix (m ⊕ n) p R) 0 0).submatrix
        (Equiv.sumAssoc m n p).symm (Equiv.sumAssoc m n p).symm =
      Matrix.fromBlocks T₁ (0 : Matrix m (n ⊕ p) R) 0 0 := by
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ => rfl
    | inr j₂₃ =>
      cases j₂₃ with
      | inl j₂ => rfl
      | inr j₃ => rfl
  | inr i₂₃ =>
    cases i₂₃ with
    | inl i₂ =>
      cases j with
      | inl j₁ => rfl
      | inr j₂₃ =>
        cases j₂₃ with
        | inl j₂ => rfl
        | inr j₃ => rfl
    | inr i₃ =>
      cases j with
      | inl j₁ => rfl
      | inr j₂₃ =>
        cases j₂₃ with
        | inl j₂ => rfl
        | inr j₃ => rfl

/-- Parabolic associativity of Siegel boundary descent across `Fin r ⊕ Fin s ⊕ Fin t`: two-step
boundary restriction `((Fin r ⊕ Fin s) ⊕ Fin t) → (Fin r ⊕ Fin s) → Fin r` along `Equiv.sumAssoc`
coincides with single-step boundary restriction from `Fin r ⊕ (Fin s ⊕ Fin t)` to `Fin r`. -/
theorem siegelPhiCoeff_parabolic_assoc (r s t : ℕ) {R A : Type*}
    [CommRing R]
    (c : Matrix (Fin r ⊕ Fin s ⊕ Fin t) (Fin r ⊕ Fin s ⊕ Fin t) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    siegelPhiCoeff r s
      (parabolicPhiCoeff (fun M =>
        c (M.submatrix (Equiv.sumAssoc (Fin r) (Fin s) (Fin t)).symm
          (Equiv.sumAssoc (Fin r) (Fin s) (Fin t)).symm))) T₁ =
      parabolicPhiCoeff c T₁ := by
  unfold siegelPhiCoeff parabolicPhiCoeff
  dsimp only
  rw [submatrix_sumAssoc_fromBlocks_boundary]

/-- Canonical block-index reassociation equivalence `(Fin (r + s) ⊕ Fin t) ≃ (Fin r ⊕ Fin (s + t))`
linking the maximal parabolic Levi decompositions `(r + s, t)` and `(r, s + t)`. -/
def parabolicAssocFinEquiv (r s t : ℕ) : (Fin (r + s) ⊕ Fin t) ≃ (Fin r ⊕ Fin (s + t)) :=
  ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin t))).trans
    (Equiv.sumAssoc (Fin r) (Fin s) (Fin t))).trans
    (Equiv.sumCongr (Equiv.refl (Fin r)) finSumFinEquiv)

private lemma parabolicAssocFinEquiv_symm_inl (r s t : ℕ) (i₁ : Fin r) :
    (parabolicAssocFinEquiv r s t).symm (Sum.inl i₁) = Sum.inl (finSumFinEquiv (Sum.inl i₁)) :=
  rfl

private lemma parabolicAssocFinEquiv_symm_inr_inl (r s t : ℕ) (i₂ : Fin s) :
    (parabolicAssocFinEquiv r s t).symm (Sum.inr (finSumFinEquiv (Sum.inl i₂))) =
      Sum.inl (finSumFinEquiv (Sum.inr i₂)) := by
  simp only [parabolicAssocFinEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.refl_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
    Sum.map_inr, Sum.map_inl, finSumFinEquiv.symm_apply_apply, Equiv.sumAssoc_symm_apply_inr_inl]

private lemma parabolicAssocFinEquiv_symm_inr_inr (r s t : ℕ) (i₃ : Fin t) :
    (parabolicAssocFinEquiv r s t).symm (Sum.inr (finSumFinEquiv (Sum.inr i₃))) =
      Sum.inr i₃ := by
  simp only [parabolicAssocFinEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.refl_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inr, finSumFinEquiv.symm_apply_apply, Equiv.sumAssoc_symm_apply_inr_inr]

private lemma submatrix_parabolicAssocFinEquiv_boundary (r s t : ℕ) {R : Type*} [CommRing R]
    (T₁ : Matrix (Fin r) (Fin r) R) :
    (Matrix.fromBlocks
        ((Matrix.fromBlocks T₁ (0 : Matrix (Fin r) (Fin s) R) 0 0).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)
        (0 : Matrix (Fin (r + s)) (Fin t) R) 0 0).submatrix
        (parabolicAssocFinEquiv r s t).symm (parabolicAssocFinEquiv r s t).symm =
      Matrix.fromBlocks T₁ (0 : Matrix (Fin r) (Fin (s + t)) R) 0 0 := by
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inl, fromBlocks_apply₁₁,
        finSumFinEquiv.symm_apply_apply]
    | inr j₂₃ =>
      obtain ⟨j₂ | j₃, rfl⟩ := finSumFinEquiv.surjective j₂₃
      · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inl,
          parabolicAssocFinEquiv_symm_inr_inl, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          finSumFinEquiv.symm_apply_apply, Matrix.zero_apply]
      · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inl,
          parabolicAssocFinEquiv_symm_inr_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr i₂₃ =>
    obtain ⟨i₂ | i₃, rfl⟩ := finSumFinEquiv.surjective i₂₃
    · cases j with
      | inl j₁ =>
        simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inl,
          parabolicAssocFinEquiv_symm_inl, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
          finSumFinEquiv.symm_apply_apply, Matrix.zero_apply]
      | inr j₂₃ =>
        obtain ⟨j₂ | j₃, rfl⟩ := finSumFinEquiv.surjective j₂₃
        · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inl,
            fromBlocks_apply₁₁, fromBlocks_apply₂₂, finSumFinEquiv.symm_apply_apply,
            Matrix.zero_apply]
        · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inl,
            parabolicAssocFinEquiv_symm_inr_inr, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
            Matrix.zero_apply]
    · cases j with
      | inl j₁ =>
        simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inr,
          parabolicAssocFinEquiv_symm_inl, fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j₂₃ =>
        obtain ⟨j₂ | j₃, rfl⟩ := finSumFinEquiv.surjective j₂₃
        · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inr,
            parabolicAssocFinEquiv_symm_inr_inl, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
            Matrix.zero_apply]
        · simp only [submatrix_apply, parabolicAssocFinEquiv_symm_inr_inr,
            fromBlocks_apply₂₂, Matrix.zero_apply]

/-- Iterated `siegelPhiCoeff` transitivity across `(r, s, t)` via `finSumFinEquiv` and
`parabolicAssocFinEquiv`: descending first from `(r + s) + t` to `r + s` and then from `r + s` to
`r` agrees identically with single-step `siegelPhiCoeff r (s + t)` descent. -/
theorem siegelPhiCoeff_finSumFin_assoc (r s t : ℕ) {R A : Type*}
    [CommRing R]
    (c : Matrix (Fin r ⊕ Fin (s + t)) (Fin r ⊕ Fin (s + t)) R → A)
    (T₁ : Matrix (Fin r) (Fin r) R) :
    siegelPhiCoeff r s
      (fun M =>
        siegelPhiCoeff (r + s) t
          (fun K => c (K.submatrix (parabolicAssocFinEquiv r s t).symm
            (parabolicAssocFinEquiv r s t).symm))
          (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) T₁ =
      siegelPhiCoeff r (s + t) c T₁ := by
  unfold siegelPhiCoeff
  dsimp only
  rw [submatrix_parabolicAssocFinEquiv_boundary]

/-! ### 6. Finite-Support Global Rational Fourier Densities and `p`-adic Integrality -/

/-- The finite-support global rational Fourier density `A_S(C₀, loc) = C₀ * ∏_{v ∈ S} loc(v)`
associated to a finite set of bad places `S`, a normalizing rational constant `C₀ ∈ ℚ`, and rational
local Siegel factors `loc : ℕ → ℚ`. -/
def globalRationalDensity (S : Finset ℕ) (C₀ : ℚ) (loc : ℕ → ℚ) : ℚ :=
  C₀ * ∏ v ∈ S, loc v

/-- Over the empty set of bad places `S = ∅`, `globalRationalDensity` reduces to the normalizing
constant `C₀`. -/
@[scoped simp]
theorem globalRationalDensity_empty (C₀ : ℚ) (loc : ℕ → ℚ) :
    globalRationalDensity ∅ C₀ loc = C₀ := by
  unfold globalRationalDensity
  rw [Finset.prod_empty, mul_one]

/-- Inserting a fresh bad place `v ∉ S` multiplies `globalRationalDensity S C₀ loc` by `loc v`. -/
theorem globalRationalDensity_insert {S : Finset ℕ} {v : ℕ} (hv : v ∉ S)
    (C₀ : ℚ) (loc : ℕ → ℚ) :
    globalRationalDensity (insert v S) C₀ loc = loc v * globalRationalDensity S C₀ loc := by
  unfold globalRationalDensity
  rw [Finset.prod_insert hv]
  ring

private lemma globalRationalDensity_union_disjoint {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (C₁ C₂ : ℚ) (loc : ℕ → ℚ) :
    globalRationalDensity (S₁ ∪ S₂) (C₁ * C₂) loc =
      globalRationalDensity S₁ C₁ loc * globalRationalDensity S₂ C₂ loc := by
  unfold globalRationalDensity
  rw [Finset.prod_union hdisj]
  ring

/-- Unnormalized disjoint Euler-product multiplicativity: for disjoint finite sets of bad places
`S₁` and `S₂`, `globalRationalDensity (S₁ ∪ S₂) 1 loc` factors as the product of the densities on
`S₁` and `S₂`. -/
theorem globalRationalDensity_disjoint_mul {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (loc : ℕ → ℚ) :
    globalRationalDensity (S₁ ∪ S₂) 1 loc =
      globalRationalDensity S₁ 1 loc * globalRationalDensity S₂ 1 loc := by
  have h := globalRationalDensity_union_disjoint hdisj 1 1 loc
  rw [one_mul] at h
  exact h

/-- Nonvanishing criterion for `globalRationalDensity`: the global rational density is nonzero if
and only if `C₀ ≠ 0` and every local factor `loc v` for `v ∈ S` is nonzero. -/
theorem globalRationalDensity_ne_zero_iff (S : Finset ℕ) (C₀ : ℚ) (loc : ℕ → ℚ) :
    globalRationalDensity S C₀ loc ≠ 0 ↔ C₀ ≠ 0 ∧ ∀ v ∈ S, loc v ≠ 0 := by
  unfold globalRationalDensity
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]

private lemma rat_prod_den_dvd (S : Finset ℕ) (loc : ℕ → ℚ) :
    (∏ v ∈ S, loc v).den ∣ ∏ v ∈ S, (loc v).den := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Rat.den_one, dvd_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Rat.mul_den_dvd (loc a) (∏ v ∈ s, loc v)).trans (Nat.mul_dvd_mul_left (loc a).den ih)

/-- Reduced denominator divisibility bound for `globalRationalDensity`: the denominator of
`globalRationalDensity S C₀ loc` divides `C₀.den * ∏_{v ∈ S} (loc v).den`. -/
theorem den_globalRationalDensity_dvd_mul_prod (S : Finset ℕ) (C₀ : ℚ) (loc : ℕ → ℚ) :
    (globalRationalDensity S C₀ loc).den ∣ C₀.den * ∏ v ∈ S, (loc v).den := by
  unfold globalRationalDensity
  exact (Rat.mul_den_dvd C₀ (∏ v ∈ S, loc v)).trans
    (Nat.mul_dvd_mul_left C₀.den (rat_prod_den_dvd S loc))

/-- Coprimality of the reduced denominator of `globalRationalDensity S C₀ loc` to an arbitrary
modulus `M` whenever `C₀.den` and each `(loc v).den` (`v ∈ S`) are coprime to `M`. -/
theorem coprime_den_globalRationalDensity {S : Finset ℕ} {C₀ : ℚ} {loc : ℕ → ℚ} {M : ℕ}
    (hC₀ : Nat.Coprime C₀.den M) (hloc : ∀ v ∈ S, Nat.Coprime (loc v).den M) :
    Nat.Coprime (globalRationalDensity S C₀ loc).den M := by
  have hprod : Nat.Coprime (∏ v ∈ S, (loc v).den) M :=
    Nat.coprime_prod_left_iff.mpr hloc
  have hmul : Nat.Coprime (C₀.den * ∏ v ∈ S, (loc v).den) M :=
    hC₀.mul_left hprod
  exact hmul.coprime_dvd_left (den_globalRationalDensity_dvd_mul_prod S C₀ loc)

private lemma prime_not_dvd_finset_prod {S : Finset ℕ} {p : ℕ} {f : ℕ → ℕ}
    (hp : p.Prime) (hf : ∀ v ∈ S, ¬ p ∣ f v) :
    ¬ p ∣ ∏ v ∈ S, f v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_ndvd : ¬ p ∣ f a := hf a (Finset.mem_insert_self a s)
    have hs_ndvd : ¬ p ∣ ∏ v ∈ s, f v :=
      ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    exact hp.not_dvd_mul ha_ndvd hs_ndvd

/-- `p`-adic integrality of `globalRationalDensity`: if `p` is prime and divides neither the
denominator of `C₀` nor the denominator of any local factor `loc v` for `v ∈ S`, then `p` does not
divide the reduced denominator of `globalRationalDensity S C₀ loc`. -/
theorem den_dvd_pow_of_local_padic_integral {S : Finset ℕ} {C₀ : ℚ} {loc : ℕ → ℚ} {p : ℕ}
    (hp : p.Prime) (hC₀ : ¬ p ∣ C₀.den) (hloc : ∀ v ∈ S, ¬ p ∣ (loc v).den) :
    ¬ p ∣ (globalRationalDensity S C₀ loc).den := by
  have hprod : ¬ p ∣ ∏ v ∈ S, (loc v).den :=
    prime_not_dvd_finset_prod hp hloc
  have hmul : ¬ p ∣ C₀.den * ∏ v ∈ S, (loc v).den :=
    hp.not_dvd_mul hC₀ hprod
  intro hdvd
  exact hmul (hdvd.trans (den_globalRationalDensity_dvd_mul_prod S C₀ loc))

private lemma finset_prod_dvd_pow_card_mul {S : Finset ℕ} {f : ℕ → ℕ} {N e : ℕ}
    (hf : ∀ v ∈ S, f v ∣ N ^ e) :
    (∏ v ∈ S, f v) ∣ N ^ (S.card * e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero, dvd_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_one_mul, add_comm (s.card * e),
      pow_add]
    have ha_dvd : f a ∣ N ^ e := hf a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ v ∈ s, f v) ∣ N ^ (s.card * e) :=
      ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    exact Nat.mul_dvd_mul ha_dvd hs_dvd

/-- Bounded-ramification prime-power denominator bound: if `C₀.den ∣ N ^ k₀` and each local factor
satisfies `(loc v).den ∣ N ^ e` for `v ∈ S`, then `(globalRationalDensity S C₀ loc).den` divides
`N ^ (k₀ + S.card * e)`. -/
theorem den_globalRationalDensity_dvd_pow {S : Finset ℕ} {C₀ : ℚ} {loc : ℕ → ℚ}
    {N k₀ e : ℕ} (hC₀ : C₀.den ∣ N ^ k₀) (hloc : ∀ v ∈ S, (loc v).den ∣ N ^ e) :
    (globalRationalDensity S C₀ loc).den ∣ N ^ (k₀ + S.card * e) := by
  rw [pow_add]
  have hprod : (∏ v ∈ S, (loc v).den) ∣ N ^ (S.card * e) :=
    finset_prod_dvd_pow_card_mul hloc
  exact (den_globalRationalDensity_dvd_mul_prod S C₀ loc).trans (Nat.mul_dvd_mul hC₀ hprod)

private lemma euler_density_two_three_eval :
    globalRationalDensity ({2, 3} : Finset ℕ) (1 / 5 : ℚ)
      (fun q : ℕ => 1 - (1 : ℚ) / (q : ℚ)) = (1 / 15 : ℚ) := by
  have hne : (2 : ℕ) ∉ ({3} : Finset ℕ) := by
    decide
  rw [show ({2, 3} : Finset ℕ) = insert 2 ({3} : Finset ℕ) from rfl]
  rw [globalRationalDensity_insert hne]
  unfold globalRationalDensity
  rw [Finset.prod_singleton]
  norm_num

/-- Sharpness of the one-way implication in `den_dvd_pow_of_local_padic_integral`: on `S = {2, 3}`
with `C₀ = 1 / 5` and Euler factors `loc(q) = 1 - 1 / q`, the prime `2` divides `(loc 2).den = 2`
for `2 ∈ S`, yet cross-place numerator/denominator cancellation yields
`globalRationalDensity S C₀ loc = 1 / 15` whose reduced denominator `15` is not divisible by `2`
(while `3` and `5` do divide `15`, and every prime `p ∉ {3, 5}` is `p`-adically integral). -/
theorem exists_bad_prime_canceled_in_globalRationalDensity :
    ∃ (S : Finset ℕ) (C₀ : ℚ) (loc : ℕ → ℚ),
      2 ∈ S ∧
      2 ∣ (loc 2).den ∧
      globalRationalDensity S C₀ loc = (1 / 15 : ℚ) ∧
      (globalRationalDensity S C₀ loc).den = 15 ∧
      ¬ 2 ∣ (globalRationalDensity S C₀ loc).den ∧
      3 ∣ (globalRationalDensity S C₀ loc).den ∧
      5 ∣ (globalRationalDensity S C₀ loc).den ∧
      ∀ p : ℕ, p.Prime → p ≠ 3 → p ≠ 5 → ¬ p ∣ (globalRationalDensity S C₀ loc).den := by
  let S : Finset ℕ := {2, 3}
  let C₀ : ℚ := 1 / 5
  let loc : ℕ → ℚ := fun q => 1 - (1 : ℚ) / (q : ℚ)
  have hden2 : (1 / 2 : ℚ).den = 2 := by
    norm_num
  have hden15 : (1 / 15 : ℚ).den = 15 := by
    norm_num
  refine ⟨S, C₀, loc, ?_, ?_, euler_density_two_three_eval, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [S, Finset.mem_insert, true_or]
  · have hloc2 : loc 2 = (1 / 2 : ℚ) := by
      dsimp only [loc]
      norm_num
    rw [hloc2, hden2]
  · rw [euler_density_two_three_eval]
    exact hden15
  · rw [euler_density_two_three_eval, hden15]
    decide
  · rw [euler_density_two_three_eval, hden15]
    decide
  · rw [euler_density_two_three_eval, hden15]
    decide
  · intro p hp hp3 hp5 hdvd
    rw [euler_density_two_three_eval, hden15] at hdvd
    have h15 : (15 : ℕ) = 3 * 5 := rfl
    rw [h15] at hdvd
    rcases hp.dvd_mul.mp hdvd with h3 | h5
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    · have hp5_prime : Nat.Prime 5 := by
        decide
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp hp5_prime).mp h5)

end UnitaryShimura.FourierJacobiDensity
