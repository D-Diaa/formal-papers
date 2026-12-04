module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

/-!
# Kronecker Polynomial Expansions, Vectorization Reshaping, and Symmetric Coefficients

This module develops the Kronecker-product polynomial calculus over arbitrary commutative rings
and fields on top of `Mathlib.LinearAlgebra.Matrix.Vec` and
`PaperLib.LinearAlgebra.Matrix.Kronecker`:

1. **Repeated Kronecker powers (`PaperLib.Matrix.kronPowVec`, `PaperLib.Matrix.kronPowMat`)**:
   `kronPowVec x k : Fin (n ^ k) → R` and
   `kronPowMat M k : Matrix (Fin (m ^ k)) (Fin (n ^ k)) R`,
   satisfying mixed-product functoriality, transpose commutation, `dotProduct` multiplicativity,
   directional derivative decomposition, and degree-homogeneity.
2. **Flattened vectorization and Roth's column identity (`PaperLib.Matrix.vecFlat`,
   `PaperLib.Matrix.unvecFlat`)**:
   explicit `R`-linear equivalences `PaperLib.Matrix.vecFlatLinearEquiv` between
   `Matrix (Fin m) (Fin n) R` and `Fin (n * m) → R` via `finProdFinEquiv`, Roth's formula
   `(kronReindex B A) *ᵥ vecFlat X = vecFlat (A * X * Bᵀ)`, and the perfect shuffle permutation
   matrix `PaperLib.Matrix.perfectShuffle` sending `vecFlat A` to `vecFlat Aᵀ` via
   `finCongr (mul_comm _ _)`.
3. **Multi-index mode permutations and symmetric Kronecker coefficients
   (`PaperLib.Matrix.IsSymmKronVec`, `PaperLib.Matrix.kronSymm`)**:
   covariant mode-permutation operators `PaperLib.Matrix.kronPermMatrix`, exact
   tensor symmetry `PaperLib.Matrix.IsSymmKronVec`, the averaging symmetrization projector
   `PaperLib.Matrix.kronSymm` over fields of characteristic zero (`[CharZero K]`), its idempotence
   and polynomial-form invariance
   `(kronSymm K n k v) ⬝ᵥ kronPowVec x k = v ⬝ᵥ kronPowVec x k`,
   multilinear polarization and uniqueness of symmetric coefficient vectors for homogeneous
   polynomial forms over characteristic-zero fields, and cyclic transpose invariance
   `vecFlat (unvecFlat _ _ _)ᵀ = _`.

## Main declarations

* `PaperLib.Matrix.kronReindex`, `PaperLib.Matrix.kronVecProd`, `PaperLib.Matrix.kronPowVec`,
  `PaperLib.Matrix.kronPowMat`, `PaperLib.Matrix.vecFlat`, `PaperLib.Matrix.unvecFlat`,
  `PaperLib.Matrix.vecFlatLinearEquiv`, `PaperLib.Matrix.perfectShuffle`.
* `PaperLib.Matrix.kronReindex_mulVec_vecFlat`, `PaperLib.Matrix.perfectShuffle_mulVec_vecFlat`,
  `PaperLib.Matrix.kronPowMat_mulVec_kronPowVec`, `PaperLib.Matrix.dotProduct_kronPowVec`,
  `PaperLib.Matrix.kronPowVec_mul_eq`.
* `PaperLib.Matrix.powFinEquiv`, `PaperLib.Matrix.iteratedKron`, `PaperLib.Matrix.kronPerm`,
  `PaperLib.Matrix.kronPermMatrix`, `PaperLib.Matrix.IsSymmKronVec`,
  `PaperLib.Matrix.kronSymm`, `PaperLib.Matrix.isSymmKronVec_kronSymm`,
  `PaperLib.Matrix.kronSymm_dotProduct_kronPowVec`,
  `PaperLib.Matrix.eq_of_isSymmKronVec_of_dotProduct_kronPowVec_eq`,
  `PaperLib.Matrix.vecFlat_transpose_unvecFlat_eq_of_isSymmKronVec`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Kronecker BigOperators

/-! ### 1. Reindexed Kronecker Products, Flattened Vectorization, and Perfect Shuffle -/

section KroneckerReindexVec

/-- `finProdFinEquiv`-reindexed Kronecker product of two `Fin`-indexed matrices:
`(kronReindex A B) (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂`. -/
def kronReindex {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Mul α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) α :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kronReindex_def {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Mul α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := by rfl

@[grind =]
theorem kronReindex_apply {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Mul α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α)
    (i : Fin (m₁ * m₂)) (j : Fin (n₁ * n₂)) :
    kronReindex A B i j = A i.divNat j.divNat * B i.modNat j.modNat := by rfl

theorem kronReindex_apply_pair {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Mul α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α)
    (i₁ : Fin m₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    kronReindex A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      A i₁ j₁ * B i₂ j₂ := by
  rw [kronReindex_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, kronecker_apply]

@[simp, grind =]
theorem kronReindex_zero_left {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [MulZeroClass α]
    (B : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex (0 : Matrix (Fin m₁) (Fin n₁) α) B = 0 := by ext i j; simp [kronReindex_apply]

@[simp, grind =]
theorem kronReindex_zero_right {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [MulZeroClass α]
    (A : Matrix (Fin m₁) (Fin n₁) α) :
    kronReindex A (0 : Matrix (Fin m₂) (Fin n₂) α) = 0 := by ext i j; simp [kronReindex_apply]

@[simp, grind =]
theorem kronReindex_one_one {m n : ℕ} {α : Type*} [MulZeroOneClass α] :
    kronReindex (1 : Matrix (Fin m) (Fin m) α) (1 : Matrix (Fin n) (Fin n) α) = 1 := by
  rw [kronReindex_def, one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem transpose_kronReindex {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [CommMagma α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    (kronReindex A B)ᵀ = kronReindex Aᵀ Bᵀ := by
  ext i j; simp [kronReindex_apply]

theorem kronReindex_add_left {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Distrib α]
    (A₁ A₂ : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex (A₁ + A₂) B = kronReindex A₁ B + kronReindex A₂ B := by
  ext i j; simp [kronReindex_apply, add_mul]

theorem kronReindex_add_right {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Distrib α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B₁ B₂ : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex A (B₁ + B₂) = kronReindex A B₁ + kronReindex A B₂ := by
  ext i j; simp [kronReindex_apply, mul_add]

theorem smul_kronReindex {m₁ n₁ m₂ n₂ : ℕ} {R α : Type*} [Mul α] [SMul R α]
    [IsScalarTower R α α] (c : R)
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex (c • A) B = c • kronReindex A B := by
  ext i j; simp [kronReindex_apply, smul_mul_assoc]

theorem kronReindex_smul {m₁ n₁ m₂ n₂ : ℕ} {R α : Type*} [Mul α] [SMul R α]
    [SMulCommClass R α α] (c : R)
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kronReindex A (c • B) = c • kronReindex A B := by
  ext i j; simp [kronReindex_apply, mul_smul_comm]

theorem kronReindex_mul {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ} {R : Type*} [CommSemiring R]
    (A₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ : Matrix (Fin n₁) (Fin p₁) R)
    (B₁ : Matrix (Fin m₂) (Fin n₂) R) (B₂ : Matrix (Fin n₂) (Fin p₂) R) :
    kronReindex (A₁ * A₂) (B₁ * B₂) = kronReindex A₁ B₁ * kronReindex A₂ B₂ := by
  rw [kronReindex_def, mul_kronecker_mul, kronReindex_def, kronReindex_def]
  exact (Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm

/-- Column-stacking vectorization of an `m × n` matrix into `Fin (n * m) → R` via
`finProdFinEquiv.symm`. -/
def vecFlat {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : Fin (n * m) → α :=
  A.vec ∘ finProdFinEquiv.symm

theorem vecFlat_def {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    vecFlat A = A.vec ∘ finProdFinEquiv.symm := by rfl

@[grind =]
theorem vecFlat_apply {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) (k : Fin (n * m)) :
    vecFlat A k = A k.modNat k.divNat := by rfl

theorem vecFlat_pair {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α)
    (j : Fin n) (i : Fin m) :
    vecFlat A (finProdFinEquiv (j, i)) = A i j := by
  rw [vecFlat_def, Function.comp_apply, Equiv.symm_apply_apply]; rfl

/-- Inverse of `PaperLib.Matrix.vecFlat`: reshapes a column vector `v : Fin (n * m) → R` into an
`m × n` matrix by taking consecutive slices of length `m` as columns. -/
def unvecFlat (m n : ℕ) {α : Type*} (v : Fin (n * m) → α) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

theorem unvecFlat_def (m n : ℕ) {α : Type*} (v : Fin (n * m) → α) :
    unvecFlat m n v = Matrix.of fun i j ↦ v (finProdFinEquiv (j, i)) := by rfl

@[grind =]
theorem unvecFlat_apply (m n : ℕ) {α : Type*} (v : Fin (n * m) → α) (i : Fin m) (j : Fin n) :
    unvecFlat m n v i j = v (finProdFinEquiv (j, i)) := by rfl

@[simp]
theorem unvecFlat_vecFlat {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    unvecFlat m n (vecFlat A) = A := by
  ext i j; rw [unvecFlat_apply, vecFlat_pair]

@[simp]
theorem vecFlat_unvecFlat {m n : ℕ} {α : Type*} (v : Fin (n * m) → α) :
    vecFlat (unvecFlat m n v) = v := by
  ext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [vecFlat_pair, unvecFlat_apply]

theorem vecFlat_injective {m n : ℕ} {α : Type*} :
    Function.Injective (vecFlat : Matrix (Fin m) (Fin n) α → Fin (n * m) → α) := by
  intro A B h
  have := congr_arg (unvecFlat m n) h
  simpa using this

@[simp]
theorem vecFlat_inj {m n : ℕ} {α : Type*} {A B : Matrix (Fin m) (Fin n) α} :
    vecFlat A = vecFlat B ↔ A = B :=
  vecFlat_injective.eq_iff

@[simp, grind =]
theorem vecFlat_zero {m n : ℕ} {α : Type*} [Zero α] :
    vecFlat (0 : Matrix (Fin m) (Fin n) α) = 0 := by rfl

@[simp, grind =]
theorem vecFlat_add {m n : ℕ} {α : Type*} [Add α] (A B : Matrix (Fin m) (Fin n) α) :
    vecFlat (A + B) = vecFlat A + vecFlat B := by rfl

@[simp, grind =]
theorem vecFlat_sub {m n : ℕ} {α : Type*} [Sub α] (A B : Matrix (Fin m) (Fin n) α) :
    vecFlat (A - B) = vecFlat A - vecFlat B := by rfl

@[simp, grind =]
theorem vecFlat_neg {m n : ℕ} {α : Type*} [Neg α] (A : Matrix (Fin m) (Fin n) α) :
    vecFlat (-A) = -vecFlat A := by rfl

@[simp, grind =]
theorem vecFlat_smul {m n : ℕ} {R α : Type*} [SMul R α] (r : R)
    (A : Matrix (Fin m) (Fin n) α) :
    vecFlat (r • A) = r • vecFlat A := by rfl

theorem vecFlat_sum {ι : Type*} {m n : ℕ} {α : Type*} [AddCommMonoid α]
    (s : Finset ι) (A : ι → Matrix (Fin m) (Fin n) α) :
    vecFlat (∑ i ∈ s, A i) = ∑ i ∈ s, vecFlat (A i) := by
  ext k; simp [vecFlat_apply, Matrix.sum_apply]

theorem dotProduct_vecFlat {m n : ℕ} {α : Type*} [AddCommMonoid α] [Mul α]
    (A B : Matrix (Fin m) (Fin n) α) :
    vecFlat A ⬝ᵥ vecFlat B = (Aᵀ * B).trace := by
  rw [← vec_dotProduct_vec A B]
  exact finProdFinEquiv.symm.sum_comp (fun ij ↦ A.vec ij * B.vec ij)

/-- Bundled `R`-linear equivalence identifying `Matrix (Fin m) (Fin n) R` with `Fin (n * m) → R`
via column-stacking vectorization `PaperLib.Matrix.vecFlat`. -/
def vecFlatLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (n * m) → R) where
  toFun := vecFlat
  invFun := unvecFlat m n
  map_add' := vecFlat_add
  map_smul' := vecFlat_smul
  left_inv := unvecFlat_vecFlat
  right_inv := vecFlat_unvecFlat

theorem vecFlatLinearEquiv_def (R : Type*) [Semiring R] (m n : ℕ) :
    vecFlatLinearEquiv R m n =
      { toFun := vecFlat, invFun := unvecFlat m n,
        map_add' := vecFlat_add, map_smul' := vecFlat_smul,
        left_inv := unvecFlat_vecFlat, right_inv := vecFlat_unvecFlat } := by rfl

@[simp, grind =]
theorem vecFlatLinearEquiv_apply {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    vecFlatLinearEquiv R m n A = vecFlat A := by rfl

@[simp, grind =]
theorem vecFlatLinearEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (v : Fin (n * m) → R) :
    (vecFlatLinearEquiv R m n).symm v = unvecFlat m n v := by rfl

/-- **Roth's column identity on `Fin`-flattened matrices**:
`(kronReindex B A) *ᵥ vecFlat X = vecFlat (A * X * Bᵀ)`. -/
theorem kronReindex_mulVec_vecFlat {l m n p : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin l) (Fin m) R) (X : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin n) R) :
    kronReindex B A *ᵥ vecFlat X = vecFlat (A * X * Bᵀ) := by
  rw [kronReindex_def, Matrix.reindex_apply, vecFlat_def, Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    kronecker_mulVec_vec]
  rfl

/-- Right-side Kronecker-vec formula `(kronReindex B 1) *ᵥ vecFlat X = vecFlat (X * Bᵀ)`. -/
theorem kronReindex_one_right_mulVec_vecFlat {m n p : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin m) (Fin n) R) :
    kronReindex B (1 : Matrix (Fin m) (Fin m) R) *ᵥ vecFlat X = vecFlat (X * Bᵀ) := by
  rw [kronReindex_mulVec_vecFlat, Matrix.one_mul]

/-- Left-side Kronecker-vec formula `(kronReindex 1 A) *ᵥ vecFlat X = vecFlat (A * X)`. -/
theorem one_kronReindex_mulVec_vecFlat {l m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin l) (Fin m) R) (X : Matrix (Fin m) (Fin n) R) :
    kronReindex (1 : Matrix (Fin n) (Fin n) R) A *ᵥ vecFlat X = vecFlat (A * X) := by
  rw [kronReindex_mulVec_vecFlat, transpose_one, Matrix.mul_one]

/-- The **perfect shuffle matrix** `S_{p × q}` of size `(p * q) × (q * p)` over `R`,
reindexed from `Matrix.kroneckerComm R (Fin p) (Fin q)` along `finProdFinEquiv`. -/
def perfectShuffle (R : Type*) [Semiring R] (p q : ℕ) :
    Matrix (Fin (p * q)) (Fin (q * p)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (kroneckerComm R (Fin p) (Fin q))

theorem perfectShuffle_def (R : Type*) [Semiring R] (p q : ℕ) :
    perfectShuffle R p q =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (kroneckerComm R (Fin p) (Fin q)) := by rfl

@[simp, grind =]
theorem perfectShuffle_apply {R : Type*} [Semiring R] {p q : ℕ}
    (i : Fin (p * q)) (j : Fin (q * p)) :
    perfectShuffle R p q i j =
      if (i.modNat, i.divNat) = (j.divNat, j.modNat) then 1 else 0 := by
  simp [perfectShuffle_def, kroneckerComm_apply]

@[simp, grind =]
theorem transpose_perfectShuffle {R : Type*} [Semiring R] (p q : ℕ) :
    (perfectShuffle R p q)ᵀ = perfectShuffle R q p := by
  ext i j
  simp [perfectShuffle_apply, and_comm, eq_comm]

theorem perfectShuffle_mul_self_swap {R : Type*} [Semiring R] (p q : ℕ) :
    perfectShuffle R p q * perfectShuffle R q p = 1 := by
  rw [perfectShuffle_def, perfectShuffle_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, kroneckerComm_mul_self_swap, Matrix.submatrix_one_equiv]

/-- For `A : Matrix (Fin p) (Fin q) R`, the perfect shuffle `S_{p × q}` maps
`vecFlat A` to `vecFlat Aᵀ`. -/
theorem perfectShuffle_mulVec_vecFlat {R : Type*} [Semiring R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) :
    perfectShuffle R p q *ᵥ vecFlat A = vecFlat Aᵀ := by
  ext k
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [perfectShuffle_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm]
  have hvec : vecFlat A ∘ finProdFinEquiv = A.vec := by
    ext x
    simp [vecFlat_def]
  rw [Function.comp_apply, Equiv.symm_apply_apply, hvec, kroneckerComm_mulVec_vec, vecFlat_pair]
  rfl

/-- Two-sided commutation identity for the perfect shuffle:
`perfectShuffle R r p * kronReindex A B * perfectShuffle R q s = kronReindex B A`. -/
theorem perfectShuffle_mul_kronReindex_mul {R : Type*} [CommSemiring R] {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin r) (Fin s) R) :
    perfectShuffle R r p * kronReindex A B * perfectShuffle R q s = kronReindex B A := by
  rw [perfectShuffle_def, perfectShuffle_def, kronReindex_def, kronReindex_def,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, kroneckerComm_mul_kronecker_mul]
  rfl

end KroneckerReindexVec

/-! ### 2. Repeated Kronecker Powers of Vectors and Matrices -/

section KroneckerPowers

/-- Repeated Kronecker product vector `x^{⊗ k} : Fin (n ^ k) → R` with `x^{⊗ 0} 0 = 1`
and `x^{⊗ (k + 1)} (finProdFinEquiv (i, j)) = x^{⊗ k} i * x j`. -/
def kronPowVec {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) : (k : ℕ) → Fin (n ^ k) → R
  | 0 => fun _ ↦ 1
  | k + 1 => fun p ↦
      let ij := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)
      kronPowVec x k ij.1 * x ij.2

@[simp, grind =]
theorem kronPowVec_zero {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (p : Fin (n ^ 0)) :
    kronPowVec x 0 p = 1 := by rfl

@[grind =]
theorem kronPowVec_succ_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (k : ℕ)
    (p : Fin (n ^ (k + 1))) :
    kronPowVec x (k + 1) p =
      kronPowVec x k (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)).1 *
        x (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)).2 := by rfl

theorem kronPowVec_succ_pair {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (k : ℕ)
    (i : Fin (n ^ k)) (j : Fin n) :
    kronPowVec x (k + 1) (Fin.cast (Nat.pow_succ n k).symm (finProdFinEquiv (i, j))) =
      kronPowVec x k i * x j := by
  simp [kronPowVec_succ_apply]

theorem kronPowVec_one_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R)
    (j : Fin (n ^ 1)) :
    kronPowVec x 1 j = x (Fin.cast (Nat.pow_one n) j) := by
  have hjlt : (Fin.cast (Nat.pow_succ n 0) j).val < n := j.isLt.trans_eq (Nat.pow_one n)
  have h1 : (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n 0) j)).1 = 0 := by
    ext
    simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.val_zero]
    exact Nat.div_eq_of_lt hjlt
  have h2 : (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n 0) j)).2 =
      Fin.cast (Nat.pow_one n) j := by
    ext
    simp only [finProdFinEquiv_symm_apply, Fin.modNat, Fin.val_cast]
    exact Nat.mod_eq_of_lt hjlt
  rw [kronPowVec_succ_apply, h1, h2, kronPowVec_zero, one_mul]

/-- Binary Kronecker vector product of two flattened vectors along `finProdFinEquiv`. -/
def kronVecProd {m n : ℕ} {α : Type*} [Mul α] (u : Fin m → α) (v : Fin n → α) :
    Fin (m * n) → α :=
  fun p ↦ u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2

theorem kronVecProd_def {m n : ℕ} {α : Type*} [Mul α] (u : Fin m → α) (v : Fin n → α) :
    kronVecProd u v = fun p ↦ u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2 := by rfl

@[grind =]
theorem kronVecProd_apply {m n : ℕ} {α : Type*} [Mul α] (u : Fin m → α) (v : Fin n → α)
    (p : Fin (m * n)) :
    kronVecProd u v p = u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2 := by rfl

theorem kronVecProd_pair {m n : ℕ} {α : Type*} [Mul α] (u : Fin m → α) (v : Fin n → α)
    (i : Fin m) (j : Fin n) :
    kronVecProd u v (finProdFinEquiv (i, j)) = u i * v j := by
  simp [kronVecProd_apply]

theorem kronReindex_mulVec_kronVecProd {m₁ n₁ m₂ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (u : Fin n₁ → R) (v : Fin n₂ → R) :
    kronReindex A B *ᵥ kronVecProd u v = kronVecProd (A *ᵥ u) (B *ᵥ v) := by
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [mulVec, dotProduct, kronVecProd_pair]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [kronReindex_apply_pair, kronVecProd_pair]
  ring

theorem kronVecProd_smul_left {m n : ℕ} {R : Type*} [Semiring R]
    (c : R) (u : Fin m → R) (v : Fin n → R) :
    kronVecProd (c • u) v = c • kronVecProd u v := by
  ext p; simp [kronVecProd_apply, smul_eq_mul, mul_assoc]

theorem kronVecProd_smul_right {m n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (u : Fin m → R) (v : Fin n → R) :
    kronVecProd u (c • v) = c • kronVecProd u v := by
  ext p; simp [kronVecProd_apply, smul_eq_mul]; ring

theorem kronVecProd_add_left {m n : ℕ} {R : Type*} [Distrib R]
    (u₁ u₂ : Fin m → R) (v : Fin n → R) :
    kronVecProd (u₁ + u₂) v = kronVecProd u₁ v + kronVecProd u₂ v := by
  ext p; simp [kronVecProd_apply, add_mul]

theorem kronVecProd_add_right {m n : ℕ} {R : Type*} [Distrib R]
    (u : Fin m → R) (v₁ v₂ : Fin n → R) :
    kronVecProd u (v₁ + v₂) = kronVecProd u v₁ + kronVecProd u v₂ := by
  ext p; simp [kronVecProd_apply, mul_add]

theorem kronVecProd_eq_vecFlat_outer {m n : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin m → R) (v : Fin n → R) :
    kronVecProd u v = vecFlat (Matrix.of fun i j ↦ v i * u j) := by
  ext p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [kronVecProd_pair, vecFlat_pair, Matrix.of_apply, mul_comm]

theorem kronPowVec_succ_eq_comp {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (k : ℕ) :
    kronPowVec x (k + 1) = kronVecProd (kronPowVec x k) x ∘ Fin.cast (Nat.pow_succ n k) := by rfl

theorem kronPowVec_smul {n : ℕ} {R : Type*} [CommSemiring R] (c : R) (x : Fin n → R) :
    ∀ k : ℕ, kronPowVec (c • x) k = c ^ k • kronPowVec x k
  | 0 => by
      ext p
      simp only [Pi.smul_apply, smul_eq_mul, kronPowVec_zero, pow_zero, mul_one]
  | k + 1 => by
      ext p
      have ih := congr_fun (kronPowVec_smul c x k)
        (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)).1
      simp only [kronPowVec_succ_apply, Pi.smul_apply, smul_eq_mul, pow_succ] at ih ⊢
      rw [ih]; ring

theorem kronPowVec_neg {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (k : ℕ) :
    kronPowVec (-x) k = (-1 : R) ^ k • kronPowVec x k := by
  simpa using kronPowVec_smul (-1 : R) x k

theorem kronPowVec_zero_vec {n : ℕ} {R : Type*} [Semiring R] :
    ∀ {k : ℕ}, 0 < k → kronPowVec (0 : Fin n → R) k = 0
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | k + 1, _ => by ext p; simp [kronPowVec_succ_apply]

theorem dotProduct_kronVecProd {m n : ℕ} {R : Type*} [CommSemiring R]
    (u₁ u₂ : Fin m → R) (v₁ v₂ : Fin n → R) :
    kronVecProd u₁ v₁ ⬝ᵥ kronVecProd u₂ v₂ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [kronVecProd_pair]; ring

private lemma fin_pow_zero_eq_zero {n : ℕ} (p : Fin (n ^ 0)) : p = ⟨0, by simp⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (p.isLt.trans_eq (pow_zero n)))

theorem dotProduct_kronPowVec {n : ℕ} {R : Type*} [CommSemiring R] (x y : Fin n → R) :
    ∀ k : ℕ, kronPowVec x k ⬝ᵥ kronPowVec y k = (x ⬝ᵥ y) ^ k
  | 0 => by
      rw [dotProduct, Finset.sum_eq_single ⟨0, by simp⟩]
      · rw [kronPowVec_zero, kronPowVec_zero, pow_zero]; exact mul_one (1 : R)
      · intro b _ hb; exact absurd (fin_pow_zero_eq_zero b) hb
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | k + 1 => by
      rw [pow_succ (x ⬝ᵥ y) k]
      calc
        kronPowVec x (k + 1) ⬝ᵥ kronPowVec y (k + 1)
            = ∑ p : Fin (n ^ (k + 1)),
                kronVecProd (kronPowVec x k) x (Fin.cast (Nat.pow_succ n k) p) *
                  kronVecProd (kronPowVec y k) y (Fin.cast (Nat.pow_succ n k) p) := by rfl
        _ = kronVecProd (kronPowVec x k) x ⬝ᵥ kronVecProd (kronPowVec y k) y :=
              (finCongr (Nat.pow_succ n k)).sum_comp
                (fun q ↦ kronVecProd (kronPowVec x k) x q * kronVecProd (kronPowVec y k) y q)
        _ = (kronPowVec x k ⬝ᵥ kronPowVec y k) * (x ⬝ᵥ y) := dotProduct_kronVecProd _ _ _ _
        _ = (x ⬝ᵥ y) ^ k * (x ⬝ᵥ y) := by rw [dotProduct_kronPowVec x y k]

/-- Repeated Kronecker product of matrices `A^{⊗ k} : Matrix (Fin (m ^ k)) (Fin (n ^ k)) R`. -/
def kronPowMat {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    (k : ℕ) → Matrix (Fin (m ^ k)) (Fin (n ^ k)) R
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 =>
      Matrix.reindex (finCongr (Nat.pow_succ m k).symm) (finCongr (Nat.pow_succ n k).symm)
        (kronReindex (kronPowMat A k) A)

@[simp, grind =]
theorem kronPowMat_zero {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    kronPowMat A 0 = Matrix.of fun _ _ ↦ 1 := by rfl

theorem kronPowMat_zero_sq {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    kronPowMat A 0 = (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) R) := by
  ext i j
  rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
  rfl

theorem kronPowMat_succ {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    kronPowMat A (k + 1) =
      Matrix.reindex (finCongr (Nat.pow_succ m k).symm) (finCongr (Nat.pow_succ n k).symm)
        (kronReindex (kronPowMat A k) A) := by rfl

theorem kronPowMat_mul_kronPowMat {l m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    ∀ k : ℕ, kronPowMat (A * B) k = kronPowMat A k * kronPowMat B k
  | 0 => by
      ext i j
      rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j, kronPowMat_zero, kronPowMat_zero,
        kronPowMat_zero, Matrix.mul_apply, Finset.sum_eq_single ⟨0, by simp⟩]
      · exact (mul_one (1 : R)).symm
      · intro b _ hb; exact absurd (fin_pow_zero_eq_zero b) hb
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | k + 1 => by
      rw [kronPowMat_succ, kronPowMat_mul_kronPowMat A B k, kronReindex_mul,
        kronPowMat_succ, kronPowMat_succ]
      simp only [Matrix.reindex_apply]
      exact (Matrix.submatrix_mul_equiv _ _ _ (finCongr (Nat.pow_succ m k)) _).symm

theorem kronPowMat_one {n : ℕ} {R : Type*} [CommSemiring R] :
    ∀ k : ℕ, kronPowMat (1 : Matrix (Fin n) (Fin n) R) k = 1
  | 0 => kronPowMat_zero_sq 1
  | k + 1 => by
      rw [kronPowMat_succ, kronPowMat_one k, kronReindex_one_one]
      simp [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem transpose_kronPowMat {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    ∀ k : ℕ, (kronPowMat A k)ᵀ = kronPowMat Aᵀ k
  | 0 => by
      ext i j
      rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
      rfl
  | k + 1 => by
      rw [kronPowMat_succ, kronPowMat_succ, Matrix.transpose_reindex, transpose_kronReindex,
        transpose_kronPowMat A k]

theorem kronPowMat_mulVec_kronPowVec {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    ∀ k : ℕ, kronPowMat A k *ᵥ kronPowVec x k = kronPowVec (A *ᵥ x) k
  | 0 => by
      ext i
      rw [fin_pow_zero_eq_zero i, mulVec, dotProduct, Finset.sum_eq_single ⟨0, by simp⟩]
      · exact mul_one (1 : R)
      · intro b _ hb; exact absurd (fin_pow_zero_eq_zero b) hb
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | k + 1 => by
      rw [kronPowMat_succ, Matrix.reindex_apply]
      ext p
      rw [Matrix.submatrix_mulVec_equiv]
      have hcast : kronPowVec x (k + 1) ∘ (finCongr (Nat.pow_succ n k)).symm =
          kronVecProd (kronPowVec x k) x := by ext q; rfl
      change (kronReindex (kronPowMat A k) A *ᵥ
          (kronPowVec x (k + 1) ∘ (finCongr (Nat.pow_succ n k)).symm))
          (Fin.cast (Nat.pow_succ m k) p) = _
      rw [hcast, kronReindex_mulVec_kronVecProd, kronPowMat_mulVec_kronPowVec A x k]
      rfl

theorem kronPowVec_mul_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) (k : ℕ) :
    kronPowVec (A *ᵥ x) k = kronPowMat A k *ᵥ kronPowVec x k :=
  (kronPowMat_mulVec_kronPowVec A x k).symm

end KroneckerPowers

/-! ### 3. Multi-Index Bijection, Mode Permutations, Symmetry, and Polarization -/

section SymmetricKronecker

/-- Multi-index equivalence `(Fin k → Fin n) ≃ Fin (n ^ k)` compatible recursively with
`finProdFinEquiv`: mode `0` slowest and mode `k - 1` fastest, matching `kronPowVec` order. -/
def powFinEquiv (n : ℕ) : (k : ℕ) → (Fin k → Fin n) ≃ Fin (n ^ k)
  | 0 =>
      { toFun := fun _ ↦ ⟨0, by simp⟩
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun α ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun p ↦ Fin.ext (by simp [Nat.lt_one_iff.mp p.isLt]) }
  | k + 1 =>
      let eSplit : (Fin (k + 1) → Fin n) ≃ (Fin k → Fin n) × Fin n :=
        { toFun := fun α ↦ (fun i ↦ α i.castSucc, α (Fin.last k))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun α ↦ Fin.snoc_init_self α
          right_inv := fun p ↦ Prod.ext (by ext i; simp) (by simp) }
      (eSplit.trans ((powFinEquiv n k).prodCongr (Equiv.refl (Fin n)))).trans
        (finProdFinEquiv.trans (finCongr (Nat.pow_succ n k).symm))

theorem powFinEquiv_zero_apply {n : ℕ} (α : Fin 0 → Fin n) :
    powFinEquiv n 0 α = ⟨0, by simp⟩ := by rfl

theorem powFinEquiv_succ_apply {n k : ℕ} (α : Fin (k + 1) → Fin n) :
    powFinEquiv n (k + 1) α =
      Fin.cast (Nat.pow_succ n k).symm
        (finProdFinEquiv (powFinEquiv n k (fun i ↦ α i.castSucc), α (Fin.last k))) := by rfl

theorem powFinEquiv_symm_succ_apply {n k : ℕ} (p : Fin (n ^ (k + 1))) :
    (powFinEquiv n (k + 1)).symm p =
      Fin.snoc
        ((powFinEquiv n k).symm (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)).1)
        (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)).2 := by rfl

/-- Evaluating `kronPowVec x k` at `powFinEquiv n k α` yields `∏ j : Fin k, x (α j)`. -/
@[simp, grind =]
theorem kronPowVec_powFinEquiv {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) : ∀ (k : ℕ) (α : Fin k → Fin n),
    kronPowVec x k (powFinEquiv n k α) = ∏ j : Fin k, x (α j)
  | 0, α => by rw [kronPowVec_zero, Fin.prod_univ_zero]
  | k + 1, α => by
      rw [powFinEquiv_succ_apply, kronPowVec_succ_pair, kronPowVec_powFinEquiv x k,
        Fin.prod_univ_castSucc]

theorem kronPowVec_apply_eq_prod {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (k : ℕ) (p : Fin (n ^ k)) :
    kronPowVec x k p = ∏ j : Fin k, x ((powFinEquiv n k).symm p j) := by
  conv_lhs => rw [← (powFinEquiv n k).apply_symm_apply p]
  exact kronPowVec_powFinEquiv x k ((powFinEquiv n k).symm p)

/-- Iterated Kronecker product of a `k`-tuple of vectors `a : Fin k → Fin n → R`, matching
`kronPowVec` ordering (`iteratedKron k a (powFinEquiv n k α) = ∏ j, a j (α j)`). -/
def iteratedKron {n : ℕ} {R : Type*} [Semiring R] :
    (k : ℕ) → (Fin k → Fin n → R) → Fin (n ^ k) → R
  | 0, _ => fun _ ↦ 1
  | k + 1, a => fun p ↦
      let ij := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ n k) p)
      iteratedKron k (fun i ↦ a i.castSucc) ij.1 * a (Fin.last k) ij.2

@[simp, grind =]
theorem iteratedKron_zero {n : ℕ} {R : Type*} [Semiring R] (a : Fin 0 → Fin n → R)
    (p : Fin (n ^ 0)) : iteratedKron 0 a p = 1 := by rfl

theorem iteratedKron_succ_pair {n : ℕ} {R : Type*} [Semiring R] (k : ℕ)
    (a : Fin (k + 1) → Fin n → R) (i : Fin (n ^ k)) (j : Fin n) :
    iteratedKron (k + 1) a (Fin.cast (Nat.pow_succ n k).symm (finProdFinEquiv (i, j))) =
      iteratedKron k (fun t ↦ a t.castSucc) i * a (Fin.last k) j := by
  simp [iteratedKron]

@[simp, grind =]
theorem iteratedKron_powFinEquiv {n : ℕ} {R : Type*} [CommSemiring R] :
    ∀ (k : ℕ) (a : Fin k → Fin n → R) (α : Fin k → Fin n),
      iteratedKron k a (powFinEquiv n k α) = ∏ j : Fin k, a j (α j)
  | 0, _, _ => by rw [iteratedKron_zero, Fin.prod_univ_zero]
  | k + 1, a, α => by
      rw [powFinEquiv_succ_apply, iteratedKron_succ_pair, iteratedKron_powFinEquiv k,
        Fin.prod_univ_castSucc]

theorem iteratedKron_const {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (k : ℕ) :
    iteratedKron k (fun _ ↦ x) = kronPowVec x k := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  simp

theorem iteratedKron_update_add {n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (a : Fin k → Fin n → R) (r : Fin k) (u v : Fin n → R) :
    iteratedKron k (Function.update a r (u + v)) =
      iteratedKron k (Function.update a r u) + iteratedKron k (Function.update a r v) := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  simp only [Pi.add_apply, iteratedKron_powFinEquiv]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have heq : ∀ w : Fin n → R,
      (∏ j ∈ Finset.univ.erase r, Function.update a r w j (α j)) =
        ∏ j ∈ Finset.univ.erase r, a j (α j) := fun w ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq (u + v), heq u, heq v, Function.update_self, Function.update_self,
    Function.update_self, Pi.add_apply, add_mul]

theorem iteratedKron_update_smul {n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (a : Fin k → Fin n → R) (r : Fin k) (c : R) (u : Fin n → R) :
    iteratedKron k (Function.update a r (c • u)) =
      c • iteratedKron k (Function.update a r u) := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  simp only [Pi.smul_apply, smul_eq_mul, iteratedKron_powFinEquiv]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have heq : ∀ w : Fin n → R,
      (∏ j ∈ Finset.univ.erase r, Function.update a r w j (α j)) =
        ∏ j ∈ Finset.univ.erase r, a j (α j) := fun w ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq (c • u), heq u, Function.update_self, Function.update_self, Pi.smul_apply,
    smul_eq_mul, mul_assoc]

/-- Permutation action of `σ : Equiv.Perm (Fin k)` on flattened Kronecker indices `Fin (n ^ k)`:
`(kronPerm n σ) (powFinEquiv n k α) = powFinEquiv n k (α ∘ σ)`. -/
def kronPerm (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (n ^ k)) :=
  (powFinEquiv n k).symm.trans
    (({ toFun := fun α ↦ α ∘ σ
        invFun := fun α ↦ α ∘ ⇑(σ⁻¹)
        left_inv := fun α ↦ funext fun j ↦ by simp
        right_inv := fun α ↦ funext fun j ↦ by simp } :
        (Fin k → Fin n) ≃ (Fin k → Fin n)).trans (powFinEquiv n k))

@[simp, grind =]
theorem kronPerm_apply (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) (α : Fin k → Fin n) :
    kronPerm n σ (powFinEquiv n k α) = powFinEquiv n k (α ∘ σ) := by
  simp [kronPerm]

@[simp, grind =]
theorem kronPerm_symm (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (kronPerm n σ).symm = kronPerm n σ⁻¹ := by
  ext p : 1
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  rw [Equiv.symm_apply_eq, kronPerm_apply, kronPerm_apply]
  congr 1
  ext j
  simp

theorem kronPerm_one (n k : ℕ) :
    kronPerm n (1 : Equiv.Perm (Fin k)) = Equiv.refl (Fin (n ^ k)) := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  rw [kronPerm_apply]
  rfl

theorem kronPerm_mul (n : ℕ) {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (p : Fin (n ^ k)) :
    kronPerm n τ (kronPerm n σ p) = kronPerm n (σ * τ) p := by
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  rw [kronPerm_apply, kronPerm_apply, kronPerm_apply]
  rfl

/-- Permutation matrix realizing the mode permutation `σ : Equiv.Perm (Fin k)` on `Fin (n ^ k)`. -/
def kronPermMatrix (R : Type*) [Semiring R] (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Matrix (Fin (n ^ k)) (Fin (n ^ k)) R :=
  Matrix.of fun i j ↦ if kronPerm n σ i = j then 1 else 0

theorem kronPermMatrix_def (R : Type*) [Semiring R] (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    kronPermMatrix R n σ = Matrix.of fun i j ↦ if kronPerm n σ i = j then 1 else 0 := by rfl

@[grind =]
theorem kronPermMatrix_apply (R : Type*) [Semiring R] (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k))
    (i j : Fin (n ^ k)) :
    kronPermMatrix R n σ i j = if kronPerm n σ i = j then 1 else 0 := by rfl

theorem mulVec_kronPermMatrix {R : Type*} [Semiring R] {n k : ℕ}
    (σ : Equiv.Perm (Fin k)) (v : Fin (n ^ k) → R) :
    kronPermMatrix R n σ *ᵥ v = v ∘ kronPerm n σ := by
  ext i
  simp only [mulVec, dotProduct, kronPermMatrix_apply, Function.comp_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem vecMul_kronPermMatrix {R : Type*} [Semiring R] {n k : ℕ}
    (σ : Equiv.Perm (Fin k)) (v : Fin (n ^ k) → R) :
    v ᵥ* kronPermMatrix R n σ = v ∘ kronPerm n σ⁻¹ := by
  ext j
  simp only [vecMul, dotProduct, kronPermMatrix_apply, Function.comp_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (kronPerm n σ⁻¹ j)]
  · have hid : kronPerm n σ (kronPerm n σ⁻¹ j) = j := by
      rw [kronPerm_mul, inv_mul_cancel, kronPerm_one, Equiv.refl_apply]
    simp [hid]
  · intro i _ hi
    have hne : kronPerm n σ i ≠ j := fun h ↦ by
      apply hi
      have := congr_arg (kronPerm n σ⁻¹) h
      rwa [kronPerm_mul, mul_inv_cancel, kronPerm_one, Equiv.refl_apply] at this
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

@[simp, grind =]
theorem transpose_kronPermMatrix {R : Type*} [Semiring R] (n : ℕ) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    (kronPermMatrix R n σ)ᵀ = kronPermMatrix R n σ⁻¹ := by
  ext i j
  simp only [transpose_apply, kronPermMatrix_apply]
  have hiff : kronPerm n σ j = i ↔ kronPerm n σ⁻¹ i = j := by
    rw [← kronPerm_symm n σ, Equiv.symm_apply_eq, eq_comm]
  simp [hiff]

theorem kronPermMatrix_mul {R : Type*} [Semiring R] (n : ℕ) {k : ℕ}
    (σ τ : Equiv.Perm (Fin k)) :
    kronPermMatrix R n σ * kronPermMatrix R n τ = kronPermMatrix R n (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, kronPermMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, kronPerm_mul]

theorem kronPermMatrix_one {R : Type*} [Semiring R] (n k : ℕ) :
    kronPermMatrix R n (1 : Equiv.Perm (Fin k)) = 1 := by
  ext i j
  simp [kronPermMatrix_apply, kronPerm_one, Matrix.one_apply]

theorem kronPermMatrix_mulVec_iteratedKron {R : Type*} [CommSemiring R] {n k : ℕ}
    (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin n → R) :
    kronPermMatrix R n σ *ᵥ iteratedKron k a = iteratedKron k (a ∘ ⇑(σ⁻¹)) := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  rw [mulVec_kronPermMatrix, Function.comp_apply, kronPerm_apply, iteratedKron_powFinEquiv,
    iteratedKron_powFinEquiv]
  exact Fintype.prod_equiv σ (fun j ↦ a j (α (σ j))) (fun i ↦ a (σ⁻¹ i) (α i)) fun j ↦ by simp

theorem kronPermMatrix_mulVec_kronPowVec {R : Type*} [CommSemiring R] {n k : ℕ}
    (σ : Equiv.Perm (Fin k)) (x : Fin n → R) :
    kronPermMatrix R n σ *ᵥ kronPowVec x k = kronPowVec x k := by
  rw [← iteratedKron_const x k]
  exact kronPermMatrix_mulVec_iteratedKron σ (fun _ : Fin k ↦ x)

/-- A coefficient vector `w : Fin (n ^ k) → R` is **symmetric**
if for every `k`-tuple `a : Fin k → Fin n → R` and every permutation `σ : Equiv.Perm (Fin k)`,
`w ⬝ᵥ iteratedKron k a = w ⬝ᵥ iteratedKron k (a ∘ σ)`. -/
@[expose] def IsSymmKronVec (n k : ℕ) {R : Type*} [CommSemiring R]
    (w : Fin (n ^ k) → R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin n → R),
    w ⬝ᵥ iteratedKron k a = w ⬝ᵥ iteratedKron k (a ∘ σ)

theorem isSymmKronVec_def (n k : ℕ) {R : Type*} [CommSemiring R] (w : Fin (n ^ k) → R) :
    IsSymmKronVec n k w =
      ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin n → R),
        w ⬝ᵥ iteratedKron k a = w ⬝ᵥ iteratedKron k (a ∘ σ) := by rfl

private lemma iteratedKron_basis_eval {n k : ℕ} {R : Type*} [CommSemiring R]
    (α β : Fin k → Fin n) :
    iteratedKron k (fun j r ↦ if r = α j then (1 : R) else 0) (powFinEquiv n k β) =
      if β = α then 1 else 0 := by
  rw [iteratedKron_powFinEquiv]
  by_cases hβα : β = α
  · simp [hβα]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβα]
    have hex : ∃ j : Fin k, β j ≠ α j := by
      by_contra h
      push Not at h
      exact hβα (funext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Entrywise characterization of symmetric Kronecker coefficient vectors: `w` is symmetric
iff it is invariant under every mode permutation `kronPerm n σ`. -/
theorem isSymmKronVec_iff_forall_perm {n k : ℕ} {R : Type*} [CommSemiring R]
    {w : Fin (n ^ k) → R} :
    IsSymmKronVec n k w ↔ ∀ (σ : Equiv.Perm (Fin k)) (p : Fin (n ^ k)),
      w (kronPerm n σ p) = w p := by
  constructor
  · intro hw σ p
    obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
    let a : Fin k → Fin n → R := fun j r ↦ if r = α j then 1 else 0
    have hdot₁ : w ⬝ᵥ iteratedKron k a = w (powFinEquiv n k α) := by
      rw [dotProduct, ← (powFinEquiv n k).sum_comp]
      rw [Finset.sum_eq_single α]
      · dsimp only [a]; rw [iteratedKron_basis_eval]; simp
      · intro β _ hβα
        dsimp only [a]
        rw [iteratedKron_basis_eval, ite_eq_right_iff.mpr (fun h ↦ absurd h hβα), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ α) hmem
    have hperm_tau : ∀ τ : Equiv.Perm (Fin k),
        w (powFinEquiv n k (α ∘ ⇑(τ⁻¹))) = w (powFinEquiv n k α) := fun τ ↦ by
      have haτ : ∀ β : Fin k → Fin n,
          iteratedKron k (a ∘ ⇑(τ⁻¹)) (powFinEquiv n k β) =
            if β = α ∘ ⇑(τ⁻¹) then 1 else 0 := fun β ↦ by
        rw [← kronPermMatrix_mulVec_iteratedKron τ a, mulVec_kronPermMatrix, Function.comp_apply,
          kronPerm_apply]
        dsimp only [a]
        rw [iteratedKron_basis_eval]
        have hiff : β ∘ τ = α ↔ β = α ∘ ⇑(τ⁻¹) :=
          ⟨fun h ↦ by subst h; ext j; simp, fun h ↦ by subst h; ext j; simp⟩
        by_cases hβ : β ∘ τ = α
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hβ) h)]
        · have hβ' : β ≠ α ∘ ⇑(τ⁻¹) := fun h ↦ hβ (hiff.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hβ')]
      have hdot₂ : w ⬝ᵥ iteratedKron k (a ∘ ⇑(τ⁻¹)) = w (powFinEquiv n k (α ∘ ⇑(τ⁻¹))) := by
        rw [dotProduct, ← (powFinEquiv n k).sum_comp]
        rw [Finset.sum_eq_single (α ∘ ⇑(τ⁻¹))]
        · simp only [haτ, ↓reduceIte, mul_one]
        · intro β _ hβα
          simp only [haτ β, ite_eq_right_iff.mpr (fun h ↦ absurd h hβα), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      exact hdot₂.symm.trans ((hw τ⁻¹ a).symm.trans hdot₁)
    rw [kronPerm_apply]
    have hinv : α ∘ ⇑((σ⁻¹)⁻¹) = α ∘ σ := by simp
    rw [← hinv]
    exact hperm_tau σ⁻¹
  · intro hperm σ a
    have heq : iteratedKron k (a ∘ σ) = kronPermMatrix R n σ⁻¹ *ᵥ iteratedKron k a := by
      rw [kronPermMatrix_mulVec_iteratedKron, inv_inv]
    rw [heq, dotProduct_mulVec, vecMul_kronPermMatrix, inv_inv]
    have hw_perm : w ∘ kronPerm n σ = w := by ext p; exact hperm σ p
    rw [hw_perm]

/-- Equivalence between `w : Fin (n ^ k) → R` being symmetric and commuting with all permutation
matrices `kronPermMatrix R n σ`. -/
@[grind =]
theorem isSymmKronVec_iff {n k : ℕ} {R : Type*} [CommSemiring R] {w : Fin (n ^ k) → R} :
    IsSymmKronVec n k w ↔
      ∀ σ : Equiv.Perm (Fin k), kronPermMatrix R n σ *ᵥ w = w := by
  rw [isSymmKronVec_iff_forall_perm]
  refine ⟨fun h σ ↦ ?_, fun h σ p ↦ ?_⟩
  · ext p; rw [mulVec_kronPermMatrix]; exact h σ p
  · have hw := congr_fun (mulVec_kronPermMatrix σ w) p
    rw [Function.comp_apply] at hw
    rw [← hw, h σ]

theorem IsSymmKronVec.zero (n k : ℕ) {R : Type*} [CommSemiring R] :
    IsSymmKronVec n k (0 : Fin (n ^ k) → R) := by
  rw [isSymmKronVec_iff]; intro σ; simp

theorem IsSymmKronVec.add {n k : ℕ} {R : Type*} [CommSemiring R] {u v : Fin (n ^ k) → R}
    (hu : IsSymmKronVec n k u) (hv : IsSymmKronVec n k v) : IsSymmKronVec n k (u + v) := by
  rw [isSymmKronVec_iff] at hu hv ⊢
  intro σ; rw [mulVec_add, hu σ, hv σ]

theorem IsSymmKronVec.sub {n k : ℕ} {R : Type*} [CommRing R] {u v : Fin (n ^ k) → R}
    (hu : IsSymmKronVec n k u) (hv : IsSymmKronVec n k v) : IsSymmKronVec n k (u - v) := by
  rw [isSymmKronVec_iff] at hu hv ⊢
  intro σ; rw [mulVec_sub, hu σ, hv σ]

theorem IsSymmKronVec.smul {n k : ℕ} {R : Type*} [CommSemiring R] (c : R)
    {v : Fin (n ^ k) → R} (hv : IsSymmKronVec n k v) : IsSymmKronVec n k (c • v) := by
  rw [isSymmKronVec_iff] at hv ⊢
  intro σ; rw [mulVec_smul, hv σ]

theorem IsSymmKronVec.neg {n k : ℕ} {R : Type*} [CommRing R] {v : Fin (n ^ k) → R}
    (hv : IsSymmKronVec n k v) : IsSymmKronVec n k (-v) := by
  rw [← neg_one_smul R v]; exact hv.smul (-1)

theorem IsSymmKronVec.sum {ι : Type*} {n k : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset ι) {f : ι → Fin (n ^ k) → R} (hf : ∀ i ∈ s, IsSymmKronVec n k (f i)) :
    IsSymmKronVec n k (∑ i ∈ s, f i) := by
  rw [isSymmKronVec_iff]
  intro σ
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (isSymmKronVec_iff.mp (hf i hi)) σ

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left
    ext i
    fin_cases i
    · exact congr_arg Fin.val h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      have h1 : σ 1 = 1 := by omega
      exact congr_arg Fin.val h1
  · right
    have h01 : σ 0 = 1 := by omega
    ext i
    fin_cases i
    · exact congr_arg Fin.val h01
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h01] at hne
      have h1 : σ 1 = 0 := by omega
      exact congr_arg Fin.val h1

/-- For degree `2`, a coefficient vector `v : Fin (n ^ 2) → R` is symmetric iff its matrix
unfolding `unvecFlat n n (v ∘ Fin.cast (Nat.pow_two n).symm)` is a symmetric matrix. -/
theorem isSymmKronVec_two_iff_isSymm_unvecFlat {n : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin (n ^ 2) → R) :
    IsSymmKronVec n 2 v ↔ (unvecFlat n n (v ∘ Fin.cast (Nat.pow_two n).symm)).IsSymm := by
  rw [isSymmKronVec_iff_forall_perm]
  have hcast : ∀ i j : Fin n,
      powFinEquiv n 2 ![i, j] = Fin.cast (Nat.pow_two n).symm (finProdFinEquiv (i, j)) := by
    intro i j
    ext
    simp only [powFinEquiv_succ_apply, powFinEquiv_zero_apply, Fin.val_cast,
      finProdFinEquiv_apply_val]
    change j.val + n * (i.val + n * 0) = j.val + n * i.val
    ring
  constructor
  · intro hv
    ext i j
    rw [transpose_apply, unvecFlat_apply, unvecFlat_apply, Function.comp_apply,
      Function.comp_apply]
    have hp := hv (Equiv.swap 0 1) (powFinEquiv n 2 ![i, j])
    rw [kronPerm_apply] at hp
    have hcomp : (![i, j] : Fin 2 → Fin n) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![j, i] := by
      ext t; fin_cases t <;> simp
    rw [hcomp, hcast j i, hcast i j] at hp
    exact hp.symm
  · intro hsym σ p
    obtain ⟨α, rfl⟩ := (powFinEquiv n 2).surjective p
    have hα : α = ![α 0, α 1] := by ext t; fin_cases t <;> rfl
    rw [hα, kronPerm_apply]
    rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
    · simp
    · have hcomp : (![α 0, α 1] : Fin 2 → Fin n) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) =
          ![α 1, α 0] := by
        ext t; fin_cases t <;> simp
      rw [hcomp, hcast (α 1) (α 0), hcast (α 0) (α 1)]
      have hij := congrFun (congrFun hsym.eq (α 1)) (α 0)
      simpa [transpose_apply, unvecFlat_apply] using hij

/-- Averaging symmetrization operator `kronSymm K n k v = (1 / k!) • ∑ σ, kronPermMatrix K n σ *ᵥ v`
over a field `K`. -/
noncomputable def kronSymm (K : Type*) [Field K] (n k : ℕ) (v : Fin (n ^ k) → K) :
    Fin (n ^ k) → K :=
  ((Nat.factorial k : K)⁻¹) • ∑ σ : Equiv.Perm (Fin k), kronPermMatrix K n σ *ᵥ v

theorem kronSymm_def (K : Type*) [Field K] (n k : ℕ) (v : Fin (n ^ k) → K) :
    kronSymm K n k v =
      ((Nat.factorial k : K)⁻¹) • ∑ σ : Equiv.Perm (Fin k), kronPermMatrix K n σ *ᵥ v := by rfl

@[simp, grind =]
theorem kronSymm_apply (K : Type*) [Field K] (n k : ℕ) (v : Fin (n ^ k) → K) (p : Fin (n ^ k)) :
    kronSymm K n k v p =
      ((Nat.factorial k : K)⁻¹) * ∑ σ : Equiv.Perm (Fin k), v (kronPerm n σ p) := by
  simp [kronSymm_def, mulVec_kronPermMatrix, smul_eq_mul]

@[simp, grind =]
theorem kronSymm_zero (K : Type*) [Field K] (n k : ℕ) :
    kronSymm K n k 0 = 0 := by
  simp [kronSymm_def]

theorem kronSymm_add (K : Type*) [Field K] (n k : ℕ) (u v : Fin (n ^ k) → K) :
    kronSymm K n k (u + v) = kronSymm K n k u + kronSymm K n k v := by
  ext p
  simp only [kronSymm_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem kronSymm_smul (K : Type*) [Field K] (n k : ℕ) (c : K) (v : Fin (n ^ k) → K) :
    kronSymm K n k (c • v) = c • kronSymm K n k v := by
  ext p
  simp only [kronSymm_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- The image `kronSymm K n k v` is always a symmetric Kronecker coefficient vector
over any field `K`. -/
theorem isSymmKronVec_kronSymm {K : Type*} [Field K] (n k : ℕ)
    (v : Fin (n ^ k) → K) : IsSymmKronVec n k (kronSymm K n k v) := by
  rw [isSymmKronVec_iff_forall_perm]
  intro τ p
  simp only [kronSymm_apply]
  congr 1
  simp_rw [kronPerm_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

/-- `kronSymm K n k` acts as the identity on vectors already satisfying `IsSymmKronVec`. -/
theorem kronSymm_eq_self_of_isSymmKronVec {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    {v : Fin (n ^ k) → K} (hv : IsSymmKronVec n k v) :
    kronSymm K n k v = v := by
  have hperm := isSymmKronVec_iff_forall_perm.mp hv
  ext p
  simp only [kronSymm_apply, hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hne : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inv_mul_cancel_left₀ hne]

/-- Symmetrization is idempotent: `kronSymm K n k (kronSymm K n k v) = kronSymm K n k v`. -/
@[simp, grind =]
theorem kronSymm_kronSymm {K : Type*} [Field K] [CharZero K] (n k : ℕ)
    (v : Fin (n ^ k) → K) :
    kronSymm K n k (kronSymm K n k v) = kronSymm K n k v :=
  kronSymm_eq_self_of_isSymmKronVec (isSymmKronVec_kronSymm n k v)

/-- Symmetrization preserves the homogeneous polynomial evaluation `v ⬝ᵥ kronPowVec x k` for all
`x : Fin n → K`. -/
@[simp, grind =]
theorem kronSymm_dotProduct_kronPowVec {K : Type*} [Field K] [CharZero K] (n k : ℕ)
    (v : Fin (n ^ k) → K) (x : Fin n → K) :
    kronSymm K n k v ⬝ᵥ kronPowVec x k = v ⬝ᵥ kronPowVec x k := by
  calc
    kronSymm K n k v ⬝ᵥ kronPowVec x k
        = ((Nat.factorial k : K)⁻¹) *
            ∑ σ : Equiv.Perm (Fin k), (kronPermMatrix K n σ *ᵥ v) ⬝ᵥ kronPowVec x k := by
          rw [kronSymm_def, smul_dotProduct, smul_eq_mul, sum_dotProduct]
    _ = ((Nat.factorial k : K)⁻¹) *
            ∑ σ : Equiv.Perm (Fin k), v ⬝ᵥ (kronPermMatrix K n σ⁻¹ *ᵥ kronPowVec x k) := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_kronPermMatrix,
            dotProduct_comm]
    _ = ((Nat.factorial k : K)⁻¹) *
            ∑ _σ : Equiv.Perm (Fin k), v ⬝ᵥ kronPowVec x k := by
          simp_rw [kronPermMatrix_mulVec_kronPowVec]
    _ = v ⬝ᵥ kronPowVec x k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          have hne : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [inv_mul_cancel_left₀ hne]

private lemma sum_powerset_neg_one_pow {k : ℕ} {R : Type*} [CommRing R] (u : Finset (Fin k)) :
    ∑ t ∈ u.powerset, (-1 : R) ^ t.card = if u = ∅ then 1 else 0 := by
  split_ifs with hu
  · subst hu; simp
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hu
    let u' := u.erase a
    have hau : a ∉ u' := Finset.notMem_erase a u
    have hins : u = insert a u' := (Finset.insert_erase ha).symm
    rw [hins, Finset.powerset_insert]
    have hdisj : Disjoint u'.powerset (u'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨s, _, rfl⟩ := ht2
      exact hau (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a s))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun t ht ↦ by
        have hat : a ∉ t := fun h ↦ hau (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hat, pow_succ]
        ring
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : a ∉ s₁ := fun h ↦ hau (Finset.mem_powerset.mp hs₁ h)
      have h2 : a ∉ s₂ := fun h ↦ hau (Finset.mem_powerset.mp hs₂ h)
      have := congr_arg (fun s ↦ s.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

private lemma sum_filter_superset_neg_one_pow {R : Type*} [CommRing R] {k : ℕ}
    (T : Finset (Fin k)) :
    (∑ s : Finset (Fin k), if T ⊆ s then (-1 : R) ^ (k - s.card) else 0) =
      if T = Finset.univ then 1 else 0 := by
  have hcompl :
      (∑ s : Finset (Fin k), if T ⊆ s then (-1 : R) ^ (k - s.card) else 0) =
        ∑ t : Finset (Fin k), if t ⊆ Tᶜ then (-1 : R) ^ t.card else 0 := by
    let eCompl : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
    refine Fintype.sum_equiv eCompl _ _ fun s ↦ ?_
    change (if T ⊆ s then (-1 : R) ^ (k - s.card) else 0) =
      if sᶜ ⊆ Tᶜ then (-1 : R) ^ (sᶜ).card else 0
    have hsub : T ⊆ s ↔ sᶜ ⊆ Tᶜ := Finset.compl_subset_compl.symm
    have hcard : k - s.card = (sᶜ).card := by
      have hc := Finset.card_compl s
      rw [Fintype.card_fin] at hc
      exact hc.symm
    by_cases hTs : T ⊆ s
    · simp [hTs, hsub.mp hTs, hcard]
    · have hsc : ¬ sᶜ ⊆ Tᶜ := fun h ↦ hTs (hsub.mpr h)
      simp [hTs, hsc]
  rw [hcompl, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun t : Finset (Fin k) ↦ t ⊆ Tᶜ) = (Tᶜ).powerset := by
    ext t; simp [Finset.mem_powerset]
  rw [hfilt, sum_powerset_neg_one_pow]
  have hiff : Tᶜ = ∅ ↔ T = Finset.univ := by simp
  by_cases hTc : Tᶜ = ∅
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hTc h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hTc) h)]
  · have hTu : T ≠ Finset.univ := fun h ↦ hTc (hiff.mpr h)
    simp [hTc, hTu]

private lemma kronPowVec_sum_finset {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin k → Fin n → R) (s : Finset (Fin k)) :
    kronPowVec (∑ i ∈ s, a i) k =
      ∑ f : Fin k → Fin k, if ∀ j, f j ∈ s then iteratedKron k (fun j ↦ a (f j)) else 0 := by
  ext p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
  rw [kronPowVec_powFinEquiv, Finset.sum_apply]
  have hterm : ∀ j : Fin k, (∑ i ∈ s, a i) (α j) =
      ∑ i : Fin k, if i ∈ s then a i (α j) else 0 := fun j ↦ by
    rw [Finset.sum_apply, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : ∀ j, f j ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h, iteratedKron_powFinEquiv]
    exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hf j) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, Pi.zero_apply]
    push Not at hf
    obtain ⟨j, hj⟩ := hf
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Polarization formula expressing `(Nat.factorial k : R) * (w ⬝ᵥ iteratedKron k a)` as an
alternating finite sum over subsets `S : Finset (Fin k)` of evaluations
`w ⬝ᵥ kronPowVec (∑ i ∈ S, a i) k`, for any symmetric coefficient vector `w : Fin (n ^ k) → R`.
-/
theorem factorial_smul_dotProduct_iteratedKron_eq_polarization {R : Type*} [CommRing R]
    {n k : ℕ} {w : Fin (n ^ k) → R} (hw : IsSymmKronVec n k w) (a : Fin k → Fin n → R) :
    (Nat.factorial k : R) * (w ⬝ᵥ iteratedKron k a) =
      ∑ s : Finset (Fin k),
        (-1 : R) ^ (k - s.card) * (w ⬝ᵥ kronPowVec (∑ i ∈ s, a i) k) := by
  classical
  have hexp : ∀ s : Finset (Fin k),
      (-1 : R) ^ (k - s.card) * (w ⬝ᵥ kronPowVec (∑ i ∈ s, a i) k) =
        ∑ f : Fin k → Fin k,
          (if Finset.univ.image f ⊆ s then (-1 : R) ^ (k - s.card) else 0) *
            (w ⬝ᵥ iteratedKron k (fun j ↦ a (f j))) := fun s ↦ by
    rw [kronPowVec_sum_finset, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff : (∀ j : Fin k, f j ∈ s) ↔ Finset.univ.image f ⊆ s := by
      simp [Finset.subset_iff]
    by_cases hf : ∀ j, f j ∈ s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hf) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf,
        ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hf, dotProduct_zero, mul_zero, zero_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hcoeff : ∀ f : Fin k → Fin k,
      (∑ s : Finset (Fin k),
        (if Finset.univ.image f ⊆ s then (-1 : R) ^ (k - s.card) else 0) *
          (w ⬝ᵥ iteratedKron k (fun j ↦ a (f j)))) =
        (if Function.Bijective f then 1 else 0) * (w ⬝ᵥ iteratedKron k a) := fun f ↦ by
    rw [← Finset.sum_mul, sum_filter_superset_neg_one_pow]
    have hsurj : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      constructor
      · intro h
        have hsur : Function.Surjective f := fun y ↦ by
          have hy : y ∈ Finset.univ.image f := by rw [h]; exact Finset.mem_univ y
          simpa [Finset.mem_image] using hy
        exact ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
      · intro h
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact h.2 y
    by_cases hbij : Function.Bijective f
    · have himg : Finset.univ.image f = Finset.univ := hsurj.mpr hbij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd himg h,
        ite_eq_left_iff.mpr fun h ↦ absurd hbij h, one_mul, one_mul]
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f hbij
      change w ⬝ᵥ iteratedKron k (a ∘ σ) = w ⬝ᵥ iteratedKron k a
      exact (hw σ a).symm
    · have himg : Finset.univ.image f ≠ Finset.univ := fun h ↦ hbij (hsurj.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h himg,
        ite_eq_right_iff.mpr fun h ↦ absurd h hbij, zero_mul, zero_mul]
  simp_rw [hcoeff, ← Finset.sum_mul]
  have hcard_bij :
      (∑ f : Fin k → Fin k, if Function.Bijective f then (1 : R) else 0) =
        (Nat.factorial k : R) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbij_card : (Finset.univ.filter (Function.Bijective : (Fin k → Fin k) → Prop)).card =
        Nat.factorial k := by
      have hcard_eq : (Finset.univ.filter (Function.Bijective : (Fin k → Fin k) → Prop)).card =
          (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
        refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun f₁ _ f₂ _ h ↦ funext fun x ↦ DFunLike.congr_fun h x)
          (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext; rfl⟩)
      rw [hcard_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hbij_card]
  rw [hcard_bij]

/-- **Polarization uniqueness for symmetric Kronecker coefficients**: over a field `K` of
characteristic zero, if `u, v : Fin (n ^ k) → K` are both symmetric (`IsSymmKronVec`) and induce
the same homogeneous polynomial `∀ x : Fin n → K, u ⬝ᵥ kronPowVec x k = v ⬝ᵥ kronPowVec x k`,
then `u = v`. -/
theorem eq_of_isSymmKronVec_of_dotProduct_kronPowVec_eq {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} {u v : Fin (n ^ k) → K}
    (hu : IsSymmKronVec n k u) (hv : IsSymmKronVec n k v)
    (heval : ∀ x : Fin n → K, u ⬝ᵥ kronPowVec x k = v ⬝ᵥ kronPowVec x k) :
    u = v := by
  have hdiff : ∀ x : Fin n → K, (u - v) ⬝ᵥ kronPowVec x k = 0 := fun x ↦ by
    rw [sub_dotProduct, heval x, sub_self]
  have hsym : IsSymmKronVec n k (u - v) := hu.sub hv
  have hpol : ∀ a : Fin k → Fin n → K, (u - v) ⬝ᵥ iteratedKron k a = 0 := fun a ↦ by
    have hfac := factorial_smul_dotProduct_iteratedKron_eq_polarization hsym a
    simp_rw [hdiff, mul_zero, Finset.sum_const_zero] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have huv : u - v = 0 := by
    ext p
    obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective p
    let a : Fin k → Fin n → K := fun j r ↦ if r = α j then 1 else 0
    have hdot := hpol a
    rw [dotProduct, ← (powFinEquiv n k).sum_comp] at hdot
    rw [Finset.sum_eq_single α] at hdot
    · dsimp only [a] at hdot
      rw [iteratedKron_basis_eval, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at hdot
      exact hdot
    · intro β _ hβα
      dsimp only [a]
      rw [iteratedKron_basis_eval, ite_eq_right_iff.mpr (fun h ↦ absurd h hβα), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  exact sub_eq_zero.mp huv

private lemma powFinEquiv_snoc_val {n k : ℕ} (α : Fin k → Fin n) (i : Fin n) :
    (powFinEquiv n (k + 1) (Fin.snoc α i)).val =
      (powFinEquiv n k α).val * n + i.val := by
  rw [powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma powFinEquiv_cons_val {n k : ℕ} (i : Fin n) (α : Fin k → Fin n) :
    (powFinEquiv n (k + 1) (Fin.cons i α)).val =
      i.val * n ^ k + (powFinEquiv n k α).val := by
  induction k with
  | zero =>
    have h0 : (powFinEquiv n 0 α).val = 0 := by
      have := (powFinEquiv n 0 α).isLt; simp only [pow_zero] at this; omega
    have hcons : (Fin.cons i α : Fin 1 → Fin n) =
        @Fin.snoc 0 (fun _ ↦ Fin n) (Fin.elim0 : Fin 0 → Fin n) i := by
      ext t; fin_cases t; rfl
    rw [hcons, powFinEquiv_snoc_val]
    have h0' : (powFinEquiv n 0 (Fin.elim0 : Fin 0 → Fin n)).val = 0 := by
      have := (powFinEquiv n 0 (Fin.elim0 : Fin 0 → Fin n)).isLt
      simp only [pow_zero] at this
      omega
    rw [h0', h0, pow_zero]
    ring
  | succ k ih =>
    have hinit : (fun t : Fin (k + 1) ↦ @Fin.cons (k + 1) (fun _ ↦ Fin n) i α t.castSucc) =
        @Fin.cons k (fun _ ↦ Fin n) i (fun t : Fin k ↦ α t.castSucc) := by
      funext t
      rcases t with ⟨_ | m, hm⟩ <;> rfl
    rw [powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val, hinit, ih,
      Fin.cons_last]
    have hsnoc : powFinEquiv n (k + 1) α =
        Fin.cast (Nat.pow_succ n k).symm
          (finProdFinEquiv (powFinEquiv n k (fun t ↦ α t.castSucc), α (Fin.last k))) :=
      powFinEquiv_succ_apply α
    have hval : (powFinEquiv n (k + 1) α).val =
        (powFinEquiv n k (fun t ↦ α t.castSucc)).val * n + (α (Fin.last k)).val := by
      rw [hsnoc, Fin.val_cast, finProdFinEquiv_apply_val]; ring
    rw [hval]
    change _ = i.val * (n ^ k * n) + _
    ring

/-- **Cyclic transpose invariance for symmetric Kronecker vectors**: if `v : Fin (n ^ (k + 1)) → R`
is symmetric (`IsSymmKronVec`) and reshaped into an `n × n ^ k` matrix `V`, then
`vecFlat Vᵀ = v ∘ Fin.cast ((mul_comm n (n ^ k)).trans (Nat.pow_succ n k).symm)`. -/
theorem vecFlat_transpose_unvecFlat_eq_of_isSymmKronVec {n k : ℕ} {R : Type*} [CommSemiring R]
    {v : Fin (n ^ (k + 1)) → R} (hv : IsSymmKronVec n (k + 1) v) :
    vecFlat (unvecFlat n (n ^ k) (v ∘ Fin.cast (Nat.pow_succ n k)))ᵀ =
      v ∘ Fin.cast ((mul_comm n (n ^ k)).trans (Nat.pow_succ n k).symm) := by
  have hperm := isSymmKronVec_iff_forall_perm.mp hv
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective j
  rw [vecFlat_pair, transpose_apply, unvecFlat_apply, Function.comp_apply, Function.comp_apply]
  have hL : Fin.cast (Nat.pow_succ n k) (finProdFinEquiv (powFinEquiv n k α, i)) =
      powFinEquiv n (k + 1) (Fin.snoc α i) := by
    ext
    change (finProdFinEquiv (powFinEquiv n k α, i)).val =
      (powFinEquiv n (k + 1) (Fin.snoc α i)).val
    rw [finProdFinEquiv_apply_val, powFinEquiv_snoc_val]
    ring
  have hR : Fin.cast ((mul_comm n (n ^ k)).trans (Nat.pow_succ n k).symm)
        (finProdFinEquiv (i, powFinEquiv n k α)) =
      powFinEquiv n (k + 1) (Fin.cons i α) := by
    ext
    change (finProdFinEquiv (i, powFinEquiv n k α)).val =
      (powFinEquiv n (k + 1) (Fin.cons i α)).val
    rw [finProdFinEquiv_apply_val, powFinEquiv_cons_val]
    ring
  let σ : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1)
  have hrot : (Fin.cons i α) ∘ σ = Fin.snoc α i := by
    ext t
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · have hlast : σ (Fin.last k) = 0 := finRotate_last
      rw [Function.comp_apply, hlast, Fin.cons_zero, Fin.snoc_last]
    · have hsucc : σ s.castSucc = s.succ := by
        simp only [σ, finRotate, Equiv.trans_apply, Fin.castSucc, finAddFlip_apply_castAdd]
        exact Fin.ext (Nat.add_comm 1 s.val)
      rw [Function.comp_apply, hsucc, Fin.cons_succ, Fin.snoc_castSucc]
  have hp : v (powFinEquiv n (k + 1) (Fin.snoc α i)) =
      v (powFinEquiv n (k + 1) (Fin.cons i α)) := by
    rw [← hrot, ← kronPerm_apply]
    exact hperm σ (powFinEquiv n (k + 1) (Fin.cons i α))
  exact (congr_arg v hL).trans (hp.trans (congr_arg v hR.symm))

/-- Concrete `Fin 2` witnesses for Kronecker symmetrization and polarization uniqueness:
explicit unsymmetric vector `w₀` in `(Fin 2)^2`, its symmetrization `kronSymm ℚ 2 2 w₀`
inducing the same quadratic form `w₀ ⬝ᵥ kronPowVec x 2`, and negative uniqueness counterexample
for non-symmetric coefficients. -/
private theorem exists_kron_symm_polarization_fin_two_witnesses :
    ∃ (w₀ : Fin (2 ^ 2) → ℚ),
      ¬ IsSymmKronVec 2 2 w₀ ∧
      IsSymmKronVec 2 2 (kronSymm ℚ 2 2 w₀) ∧
      kronSymm ℚ 2 2 w₀ ≠ w₀ ∧
      (∀ x : Fin 2 → ℚ,
        kronSymm ℚ 2 2 w₀ ⬝ᵥ kronPowVec x 2 = w₀ ⬝ᵥ kronPowVec x 2) ∧
      unvecFlat 2 2 ((kronSymm ℚ 2 2 w₀) ∘ Fin.cast (Nat.pow_two 2).symm) =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then 0 else (1 / 2 : ℚ)) := by
  let w₀ : Fin (2 ^ 2) → ℚ := fun p ↦ if p.val = 1 then 1 else 0
  have hnot : ¬ IsSymmKronVec 2 2 w₀ := by
    intro hsym
    have hperm := isSymmKronVec_iff_forall_perm.mp hsym (Equiv.swap 0 1) (powFinEquiv 2 2 ![0, 1])
    have hp01 : (powFinEquiv 2 2 ![0, 1]).val = 1 := by
      have : powFinEquiv 2 2 ![0, 1] =
          Fin.cast (Nat.pow_two 2).symm (finProdFinEquiv (0, 1)) := by
        ext
        simp only [powFinEquiv_succ_apply, powFinEquiv_zero_apply, Fin.val_cast,
          finProdFinEquiv_apply_val]
        norm_num
      rw [this, Fin.val_cast, finProdFinEquiv_apply_val]
      norm_num
    have hp10 : (kronPerm 2 (Equiv.swap 0 1) (powFinEquiv 2 2 ![0, 1])).val = 2 := by
      rw [kronPerm_apply]
      have hcomp : (![0, 1] : Fin 2 → Fin 2) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![1, 0] := by
        ext t; fin_cases t <;> simp
      rw [hcomp]
      simp only [powFinEquiv_succ_apply, powFinEquiv_zero_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      norm_num
    simp [w₀, hp01, hp10] at hperm
  have hsym : IsSymmKronVec 2 2 (kronSymm ℚ 2 2 w₀) := isSymmKronVec_kronSymm 2 2 w₀
  have hne : kronSymm ℚ 2 2 w₀ ≠ w₀ := fun h ↦ hnot (h ▸ hsym)
  have hdot :
      ∀ x : Fin 2 → ℚ, kronSymm ℚ 2 2 w₀ ⬝ᵥ kronPowVec x 2 = w₀ ⬝ᵥ kronPowVec x 2 :=
    fun x ↦ kronSymm_dotProduct_kronPowVec 2 2 w₀ x
  have hmat : unvecFlat 2 2 ((kronSymm ℚ 2 2 w₀) ∘ Fin.cast (Nat.pow_two 2).symm) =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then 0 else (1 / 2 : ℚ)) := by
    have hperm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact perm_fin_two_eq_one_or_swap σ
    have h1ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro h
      have := DFunLike.congr_fun h 0
      simp at this
    have hp_cast : ∀ a b : Fin 2, Fin.cast (Nat.pow_two 2).symm (finProdFinEquiv (a, b)) =
        powFinEquiv 2 2 ![a, b] := fun a b ↦ by
      ext
      simp only [powFinEquiv_succ_apply, powFinEquiv_zero_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      change b.val + 2 * a.val = b.val + 2 * (a.val + 2 * 0)
      ring
    have hswap_comp : ∀ a b : Fin 2,
        (![a, b] : Fin 2 → Fin 2) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, a] := fun a b ↦ by
      ext t; fin_cases t <;> simp
    have hp_val : ∀ a b : Fin 2, (powFinEquiv 2 2 ![a, b]).val = 2 * a.val + b.val := fun a b ↦ by
      rw [← hp_cast a b, Fin.val_cast, finProdFinEquiv_apply_val]
      ring
    ext i j
    rw [unvecFlat_apply, Function.comp_apply, kronSymm_apply, hperm_univ, Finset.sum_pair h1ne,
      kronPerm_one, Equiv.refl_apply, hp_cast j i, kronPerm_apply, hswap_comp j i]
    fin_cases i <;> fin_cases j <;> simp [w₀, hp_val]
  exact ⟨w₀, hnot, hsym, hne, hdot, hmat⟩

end SymmetricKronecker

end PaperLib.Matrix
