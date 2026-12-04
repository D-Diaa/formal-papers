module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Hierarchical $\mathcal{H}^2$ Matrices, Block Cluster Bases, and Coarse-Grid Reductions

Algebraic, recursive, and positive-definite foundations for one-level and multilevel
$\mathcal{H}^2$ (hierarchical block low-rank) matrices and Petrov–Galerkin / Galerkin coarse-grid
reductions built directly on `Matrix.blockDiagonal'`, `Matrix.amgCoarseMatrix`,
`Matrix.posDef_amgCoarseMatrix`, and `Matrix.energyQuad`:

1. **One-level near/far $\mathcal{H}^2$ decomposition (`Matrix.h2OneLevelMatrix`)**:
   - `h2OneLevelMatrix D U S V = D + U * S * V` with definitional expansion, zero/identity
     simplifications, `transpose`, `conjTranspose`, `mulVec`, and entrywise `apply` formulas.
   - Specialization to block-diagonal cluster bases `Matrix.blockDiagonal' u` and
     `Matrix.blockDiagonal' v` on sigma-indexed spaces `(Σ i, m i) → R`: diagonal and
     off-diagonal block evaluations (`h2OneLevelMatrix_blockDiagonal'_apply_eq`,
     `h2OneLevelMatrix_blockDiagonal'_apply_ne`), blockwise left- and right-isometry criteria
     (`transpose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff`,
     `blockDiagonal'_mul_transpose_blockDiagonal'_eq_one_iff`), column-injectivity from left
     isometry (`injective_mulVec_of_transpose_mul_eq_one`), and blockwise injectivity
     (`injective_mulVec_blockDiagonal'_iff`, `injective_mulVec_blockDiagonal'`).
2. **Multilevel recursive $\mathcal{H}^2$ matrix trees (`Matrix.H2Mat`)**:
   - Inductive tree `H2Mat R I` with `leaf` and `split` constructors, assembled operator
     `H2Mat.toMatrix`, `H2Mat.depth`, and recursive matrix-vector `H2Mat.downwardSweep`
     satisfying `H2Mat.downwardSweep_eq_toMatrix_mulVec`.
3. **Hierarchical Petrov–Galerkin and Galerkin coarse operators (`Matrix.amgCoarseMatrix`)**:
   - General Petrov–Galerkin expansion (`Matrix.amgCoarseMatrix_h2OneLevel`), isometric collapse
     of far-field transfer factors (`Matrix.h2Coarse_eq_add_of_isometry`,
     `Matrix.h2Coarse_symm_eq_add_of_isometry`), and recursive depth-reducing preservation on
     `H2Mat.split` (`Matrix.amgCoarseMatrix_toMatrix_split_split`,
     `Matrix.amgCoarseMatrix_h2Mat_split_split`).
   - Symmetry, Hermitianity, positive definiteness, and `energyQuad` inheritance
     (`Matrix.isSymm_h2OneLevel`, `Matrix.isHermitian_h2OneLevel`,
     `Matrix.posDef_h2OneLevel_of_posDef`, `Matrix.posDef_h2Coarse_of_posDef`,
     `Matrix.posDef_amgCoarseMatrix_blockDiagonal'`,
     `Matrix.PosDef.energyQuad_amgErrorPropagation_blockDiagonal'_le`).
4. **Nontrivial positive and negative witnesses over `ℝ`**:
   - Positive `Fin 2 × Fin 2` → `Fin 2 × Fin 1` orthonormal cluster witness with SPD
     near+far operator `D + U * S * Uᵀ` and strictly smaller SPD coarse matrix `Uᵀ * D * U + S`,
     plus a depth-`2` multilevel coarsening witness.
   - Negative witnesses for non-orthonormal transfer (`Uᵀ * U ≠ 1` failing exact `S` collapse)
     and rank-deficient block-diagonal transfer (one zero block breaking `PosDef` of
     `amgCoarseMatrix`).

## Main declarations

- `Matrix.h2OneLevelMatrix`, `Matrix.h2OneLevelMatrix_def`, `Matrix.h2OneLevelMatrix_apply`,
  `Matrix.h2OneLevelMatrix_zero_D`, `Matrix.h2OneLevelMatrix_zero_U`,
  `Matrix.h2OneLevelMatrix_zero_S`, `Matrix.h2OneLevelMatrix_zero_V`,
  `Matrix.h2OneLevelMatrix_one_U_V`, `Matrix.h2OneLevelMatrix_transpose`,
  `Matrix.h2OneLevelMatrix_conjTranspose`, `Matrix.h2OneLevelMatrix_mulVec`,
  `Matrix.h2OneLevelMatrix_blockDiagonal'_apply`,
  `Matrix.h2OneLevelMatrix_blockDiagonal'_apply_eq`,
  `Matrix.h2OneLevelMatrix_blockDiagonal'_apply_ne`,
  `Matrix.transpose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff`,
  `Matrix.blockDiagonal'_mul_transpose_blockDiagonal'_eq_one_iff`,
  `Matrix.conjTranspose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff`,
  `Matrix.blockDiagonal'_mul_conjTranspose_blockDiagonal'_eq_one_iff`,
  `Matrix.injective_mulVec_of_transpose_mul_eq_one`,
  `Matrix.injective_mulVec_of_conjTranspose_mul_eq_one`,
  `Matrix.injective_mulVec_blockDiagonal'_iff`, `Matrix.injective_mulVec_blockDiagonal'`,
  `Matrix.H2Mat`, `Matrix.H2Mat.toMatrix`, `Matrix.H2Mat.depth`, `Matrix.H2Mat.downwardSweep`,
  `Matrix.H2Mat.downwardSweep_eq_toMatrix_mulVec`, `Matrix.amgCoarseMatrix_h2OneLevelMatrix`,
  `Matrix.amgCoarseMatrix_h2OneLevel`, `Matrix.h2Coarse_eq_add_of_isometry`,
  `Matrix.h2Coarse_symm_eq_add_of_isometry`,
  `Matrix.h2Coarse_eq_add_of_conjTranspose_isometry`,
  `Matrix.h2Coarse_hermitian_eq_add_of_isometry`, `Matrix.amgCoarseMatrix_toMatrix_split`,
  `Matrix.amgCoarseMatrix_toMatrix_split_split`, `Matrix.amgCoarseMatrix_h2Mat_split_split`,
  `Matrix.isSymm_h2OneLevel`, `Matrix.isHermitian_h2OneLevel`,
  `Matrix.posDef_h2OneLevel_of_posDef`, `Matrix.posDef_h2Coarse_of_posDef`,
  `Matrix.posDef_h2Coarse_of_isometry`, `Matrix.posDef_h2Coarse_transpose_of_isometry`,
  `Matrix.posDef_amgCoarseMatrix_blockDiagonal'`,
  `Matrix.PosDef.energyQuad_amgErrorPropagation_blockDiagonal'_le`,
  `Matrix.exists_h2Coarse_blockDiagonal'_posDef_witness`,
  `Matrix.exists_h2Mat_depth_two_coarsen_witness`,
  `Matrix.exists_nonIsometry_amgCoarseMatrix_ne`,
  `Matrix.exists_blockDiagonal'_not_injective_not_posDef`.
-/

@[expose] public section

namespace Matrix

universe u

/-! ### 1. One-level block near/far $\mathcal{H}^2$ matrix decomposition -/

section OneLevelH2

section SemiringCore

variable {I₁ I₂ J₁ J₂ R : Type*} [Fintype J₁] [Fintype J₂] [Semiring R]

/-- One-level near-plus-far $\mathcal{H}^2$ matrix decomposition `D + U * S * V`, where `D`
represents near-field interactions and `U * S * V` represents factorized far-field interactions. -/
def h2OneLevelMatrix (D : Matrix I₁ I₂ R) (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R)
    (V : Matrix J₂ I₂ R) : Matrix I₁ I₂ R :=
  D + U * S * V

/-- Definitional expansion of `Matrix.h2OneLevelMatrix`. -/
theorem h2OneLevelMatrix_def (D : Matrix I₁ I₂ R) (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R)
    (V : Matrix J₂ I₂ R) : h2OneLevelMatrix D U S V = D + U * S * V := by rfl

@[simp, grind =] theorem h2OneLevelMatrix_apply (D : Matrix I₁ I₂ R) (U : Matrix I₁ J₁ R)
    (S : Matrix J₁ J₂ R) (V : Matrix J₂ I₂ R) (i : I₁) (j : I₂) :
    h2OneLevelMatrix D U S V i j = D i j + (U * S * V) i j := by rfl

@[simp, grind =] theorem h2OneLevelMatrix_zero_D (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R)
    (V : Matrix J₂ I₂ R) : h2OneLevelMatrix (0 : Matrix I₁ I₂ R) U S V = U * S * V := by
  simp [h2OneLevelMatrix_def]

@[simp, grind =] theorem h2OneLevelMatrix_zero_U (D : Matrix I₁ I₂ R) (S : Matrix J₁ J₂ R)
    (V : Matrix J₂ I₂ R) : h2OneLevelMatrix D (0 : Matrix I₁ J₁ R) S V = D := by
  simp [h2OneLevelMatrix_def]

@[simp, grind =] theorem h2OneLevelMatrix_zero_S (D : Matrix I₁ I₂ R) (U : Matrix I₁ J₁ R)
    (V : Matrix J₂ I₂ R) : h2OneLevelMatrix D U (0 : Matrix J₁ J₂ R) V = D := by
  simp [h2OneLevelMatrix_def]

@[simp, grind =] theorem h2OneLevelMatrix_zero_V (D : Matrix I₁ I₂ R) (U : Matrix I₁ J₁ R)
    (S : Matrix J₁ J₂ R) : h2OneLevelMatrix D U S (0 : Matrix J₂ I₂ R) = D := by
  simp [h2OneLevelMatrix_def]

@[simp, grind =] theorem h2OneLevelMatrix_one_U_V [DecidableEq I₁] [DecidableEq I₂]
    [Fintype I₁] [Fintype I₂] (D : Matrix I₁ I₂ R) (S : Matrix I₁ I₂ R) :
    h2OneLevelMatrix D (1 : Matrix I₁ I₁ R) S (1 : Matrix I₂ I₂ R) = D + S := by
  simp [h2OneLevelMatrix_def]

/-- Action of a one-level $\mathcal{H}^2$ matrix on a vector:
`h2OneLevelMatrix D U S V *ᵥ x = D *ᵥ x + U *ᵥ (S *ᵥ (V *ᵥ x))`. -/
theorem h2OneLevelMatrix_mulVec [Fintype I₂] (D : Matrix I₁ I₂ R)
    (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R) (V : Matrix J₂ I₂ R) (x : I₂ → R) :
    h2OneLevelMatrix D U S V *ᵥ x = D *ᵥ x + U *ᵥ (S *ᵥ (V *ᵥ x)) := by
  rw [h2OneLevelMatrix_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

end SemiringCore

/-- Conjugate-transpose identity for `Matrix.h2OneLevelMatrix`:
`(D + U * S * V)ᴴ = Dᴴ + Vᴴ * Sᴴ * Uᴴ`. -/
@[simp, grind =] theorem h2OneLevelMatrix_conjTranspose {I₁ I₂ J₁ J₂ R : Type*}
    [Fintype J₁] [Fintype J₂] [Semiring R] [StarRing R] (D : Matrix I₁ I₂ R)
    (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R) (V : Matrix J₂ I₂ R) :
    (h2OneLevelMatrix D U S V)ᴴ = h2OneLevelMatrix Dᴴ Vᴴ Sᴴ Uᴴ := by
  simp only [h2OneLevelMatrix_def, conjTranspose_add, conjTranspose_mul, Matrix.mul_assoc]

/-- Transpose identity for `Matrix.h2OneLevelMatrix` over a commutative semiring:
`(D + U * S * V)ᵀ = Dᵀ + Vᵀ * Sᵀ * Uᵀ`. -/
@[simp, grind =] theorem h2OneLevelMatrix_transpose {I₁ I₂ J₁ J₂ R : Type*}
    [Fintype J₁] [Fintype J₂] [CommSemiring R] (D : Matrix I₁ I₂ R)
    (U : Matrix I₁ J₁ R) (S : Matrix J₁ J₂ R) (V : Matrix J₂ I₂ R) :
    (h2OneLevelMatrix D U S V)ᵀ = h2OneLevelMatrix Dᵀ Vᵀ Sᵀ Uᵀ := by
  simp only [h2OneLevelMatrix_def, transpose_add, transpose_mul, Matrix.mul_assoc]

end OneLevelH2

section BlockClusterBases

/-- Action of a dependent block-diagonal matrix `Matrix.blockDiagonal' M` on a sigma-indexed
vector `x` acts blockwise on each cluster. -/
@[simp, grind =] private theorem blockDiagonal'_mulVec {ι : Type*} {m n : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (n i)] {R : Type*} [NonUnitalNonAssocSemiring R]
    (M : ∀ i, Matrix (m i) (n i) R) (x : (Σ i, n i) → R) (k : ι) (i : m k) :
    (blockDiagonal' M *ᵥ x) ⟨k, i⟩ = (M k *ᵥ fun j ↦ x ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct, blockDiagonal'_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j hj
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hj.symm, zero_mul]

/-- Entrywise block formula for a one-level $\mathcal{H}^2$ matrix with block-diagonal cluster
bases `U = Matrix.blockDiagonal' u` and `V = Matrix.blockDiagonal' v`. -/
theorem h2OneLevelMatrix_blockDiagonal'_apply {ι : Type*} {m n r₁ r₂ : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (r₁ i)] [∀ i, Fintype (r₂ i)]
    {R : Type*} [Semiring R] (D : Matrix (Σ i, m i) (Σ i, n i) R)
    (u : ∀ i, Matrix (m i) (r₁ i) R) (S : Matrix (Σ i, r₁ i) (Σ i, r₂ i) R)
    (v : ∀ i, Matrix (r₂ i) (n i) R) (k k' : ι) (i : m k) (j : n k') :
    h2OneLevelMatrix D (blockDiagonal' u) S (blockDiagonal' v) ⟨k, i⟩ ⟨k', j⟩ =
      D ⟨k, i⟩ ⟨k', j⟩ +
        (u k * (Matrix.of fun a b ↦ S ⟨k, a⟩ ⟨k', b⟩) * v k') i j := by
  have hS : (blockDiagonal' u * S * blockDiagonal' v) ⟨k, i⟩ ⟨k', j⟩ =
      (u k * (Matrix.of fun a b ↦ S ⟨k, a⟩ ⟨k', b⟩) * v k') i j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Fintype.sum_eq_single k]
    · simp only [blockDiagonal'_apply_eq, Matrix.mul_apply, Matrix.of_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma]
      calc ∑ a : r₁ k, u k i a *
            ∑ x : ι, ∑ b : r₂ x, S ⟨k, a⟩ ⟨x, b⟩ * blockDiagonal' v ⟨x, b⟩ ⟨k', j⟩
        _ = ∑ a : r₁ k, u k i a * ∑ b : r₂ k', S ⟨k, a⟩ ⟨k', b⟩ * v k' b j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_eq_single k']
          · simp only [blockDiagonal'_apply_eq]
          · intro l hl
            exact Finset.sum_eq_zero fun b _ ↦ by
              rw [blockDiagonal'_apply_ne v b j hl, mul_zero]
        _ = ∑ a : r₁ k, ∑ b : r₂ k', u k i a * S ⟨k, a⟩ ⟨k', b⟩ * v k' b j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ b : r₂ k', (∑ a : r₁ k, u k i a * S ⟨k, a⟩ ⟨k', b⟩) * v k' b j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    · intro l hl
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [blockDiagonal'_apply_ne u i a hl.symm, zero_mul]
  rw [h2OneLevelMatrix_apply, hS]

/-- Diagonal-cluster entry formula (`k = k'`) for `Matrix.h2OneLevelMatrix` with block-diagonal
cluster bases, expressed via `Matrix.blockDiag' S k`. -/
theorem h2OneLevelMatrix_blockDiagonal'_apply_eq {ι : Type*} {m n r₁ r₂ : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (r₁ i)] [∀ i, Fintype (r₂ i)]
    {R : Type*} [Semiring R] (D : Matrix (Σ i, m i) (Σ i, n i) R)
    (u : ∀ i, Matrix (m i) (r₁ i) R) (S : Matrix (Σ i, r₁ i) (Σ i, r₂ i) R)
    (v : ∀ i, Matrix (r₂ i) (n i) R) (k : ι) (i : m k) (j : n k) :
    h2OneLevelMatrix D (blockDiagonal' u) S (blockDiagonal' v) ⟨k, i⟩ ⟨k, j⟩ =
      D ⟨k, i⟩ ⟨k, j⟩ + (u k * blockDiag' S k * v k) i j := by
  rw [h2OneLevelMatrix_blockDiagonal'_apply]
  rfl

/-- Off-diagonal-cluster entry formula (`k ≠ k'`) when the near-field matrix `D = blockDiagonal' d`
is block-diagonal: only the factorized far-field block `(u k) * S_{k, k'} * (v k')` contributes. -/
theorem h2OneLevelMatrix_blockDiagonal'_apply_ne {ι : Type*} {m n r₁ r₂ : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (r₁ i)] [∀ i, Fintype (r₂ i)]
    {R : Type*} [Semiring R] (d : ∀ i, Matrix (m i) (n i) R)
    (u : ∀ i, Matrix (m i) (r₁ i) R) (S : Matrix (Σ i, r₁ i) (Σ i, r₂ i) R)
    (v : ∀ i, Matrix (r₂ i) (n i) R) {k k' : ι} (i : m k) (j : n k') (h : k ≠ k') :
    h2OneLevelMatrix (blockDiagonal' d) (blockDiagonal' u) S (blockDiagonal' v) ⟨k, i⟩ ⟨k', j⟩ =
      (u k * (Matrix.of fun a b ↦ S ⟨k, a⟩ ⟨k', b⟩) * v k') i j := by
  rw [h2OneLevelMatrix_blockDiagonal'_apply, blockDiagonal'_apply_ne d i j h, zero_add]

/-- A block-diagonal cluster basis `Matrix.blockDiagonal' u` satisfies `Uᵀ * U = 1` if and only
if every cluster block satisfies `(u i)ᵀ * u i = 1`. -/
theorem transpose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff {ι : Type*} {m r : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (r i)]
    {R : Type*} [Semiring R] (u : ∀ i, Matrix (m i) (r i) R) :
    (blockDiagonal' u)ᵀ * blockDiagonal' u = 1 ↔ ∀ i, (u i)ᵀ * u i = 1 := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj,
    funext_iff]
  simp only [Pi.one_apply]

/-- A block-diagonal cluster basis `Matrix.blockDiagonal' v` satisfies `V * Vᵀ = 1` if and only
if every cluster block satisfies `v i * (v i)ᵀ = 1`. -/
theorem blockDiagonal'_mul_transpose_blockDiagonal'_eq_one_iff {ι : Type*} {r n : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (r i)] [∀ i, Fintype (n i)]
    {R : Type*} [Semiring R] (v : ∀ i, Matrix (r i) (n i) R) :
    blockDiagonal' v * (blockDiagonal' v)ᵀ = 1 ↔ ∀ i, v i * (v i)ᵀ = 1 := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj,
    funext_iff]
  simp only [Pi.one_apply]

/-- Conjugate-transpose left-isometry equivalence for block-diagonal cluster bases:
`(blockDiagonal' u)ᴴ * blockDiagonal' u = 1 ↔ ∀ i, (u i)ᴴ * u i = 1`. -/
theorem conjTranspose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff {ι : Type*} {m r : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (r i)]
    {R : Type*} [Semiring R] [StarRing R] (u : ∀ i, Matrix (m i) (r i) R) :
    (blockDiagonal' u)ᴴ * blockDiagonal' u = 1 ↔ ∀ i, (u i)ᴴ * u i = 1 := by
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj,
    funext_iff]
  simp only [Pi.one_apply]

/-- Conjugate-transpose right-isometry equivalence for block-diagonal cluster bases:
`blockDiagonal' v * (blockDiagonal' v)ᴴ = 1 ↔ ∀ i, v i * (v i)ᴴ = 1`. -/
theorem blockDiagonal'_mul_conjTranspose_blockDiagonal'_eq_one_iff {ι : Type*} {r n : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (r i)] [∀ i, Fintype (n i)]
    {R : Type*} [Semiring R] [StarRing R] (v : ∀ i, Matrix (r i) (n i) R) :
    blockDiagonal' v * (blockDiagonal' v)ᴴ = 1 ↔ ∀ i, v i * (v i)ᴴ = 1 := by
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj,
    funext_iff]
  simp only [Pi.one_apply]

/-- Any matrix `U` with a transpose left inverse (`Uᵀ * U = 1`) has injective `mulVec`. -/
theorem injective_mulVec_of_transpose_mul_eq_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Semiring R] {U : Matrix m n R} (hU : Uᵀ * U = 1) :
    Function.Injective U.mulVec := by
  intro x y hxy
  have h := congr_arg (Uᵀ *ᵥ ·) hxy
  simpa only [mulVec_mulVec, hU, one_mulVec] using h

/-- Any matrix `U` with a conjugate-transpose left inverse (`Uᴴ * U = 1`) has injective
`mulVec`. -/
theorem injective_mulVec_of_conjTranspose_mul_eq_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Semiring R] [Star R] {U : Matrix m n R} (hU : Uᴴ * U = 1) :
    Function.Injective U.mulVec := by
  intro x y hxy
  have h := congr_arg (Uᴴ *ᵥ ·) hxy
  simpa only [mulVec_mulVec, hU, one_mulVec] using h

/-- Column-injectivity of a dependent block-diagonal matrix `Matrix.blockDiagonal' u` is
equivalent to column-injectivity of every cluster block `u i`. -/
theorem injective_mulVec_blockDiagonal'_iff {ι : Type*} {m r : ι → Type*} [DecidableEq ι]
    [Fintype ι] [∀ i, Fintype (r i)] {R : Type*} [NonUnitalNonAssocSemiring R]
    (u : ∀ i, Matrix (m i) (r i) R) :
    Function.Injective (blockDiagonal' u).mulVec ↔ ∀ i, Function.Injective (u i).mulVec := by
  refine ⟨fun h i x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · let x' : (Σ k, r k) → R := fun ⟨k, j⟩ ↦ if hk : k = i then x (hk ▸ j) else 0
    let y' : (Σ k, r k) → R := fun ⟨k, j⟩ ↦ if hk : k = i then y (hk ▸ j) else 0
    have hmul : blockDiagonal' u *ᵥ x' = blockDiagonal' u *ᵥ y' := by
      ext ⟨k, a⟩
      rw [blockDiagonal'_mulVec, blockDiagonal'_mulVec]
      by_cases hk : k = i
      · subst hk
        simpa [x', y'] using congr_fun hxy a
      · have hx0 : (fun j ↦ x' ⟨k, j⟩) = 0 := funext fun j ↦ dite_eq_right hk
        have hy0 : (fun j ↦ y' ⟨k, j⟩) = 0 := funext fun j ↦ dite_eq_right hk
        rw [hx0, hy0]
    have heq := congr_fun (h hmul)
    ext j
    simpa [x', y'] using heq ⟨i, j⟩
  · ext ⟨k, j⟩
    have hmul : u k *ᵥ (fun a ↦ x ⟨k, a⟩) = u k *ᵥ (fun a ↦ y ⟨k, a⟩) := by
      ext a
      simpa only [blockDiagonal'_mulVec] using congr_fun hxy ⟨k, a⟩
    exact congr_fun (h k hmul) j

/-- If every cluster block `u i` has injective `mulVec`, then `Matrix.blockDiagonal' u` has
injective `mulVec`. -/
theorem injective_mulVec_blockDiagonal' {ι : Type*} {m r : ι → Type*} [DecidableEq ι]
    [Fintype ι] [∀ i, Fintype (r i)] {R : Type*} [NonUnitalNonAssocSemiring R]
    {u : ∀ i, Matrix (m i) (r i) R} (hu : ∀ i, Function.Injective (u i).mulVec) :
    Function.Injective (blockDiagonal' u).mulVec :=
  (injective_mulVec_blockDiagonal'_iff u).mpr hu

end BlockClusterBases

/-! ### 2. Multilevel recursive $\mathcal{H}^2$ matrix trees (`Matrix.H2Mat`) -/

section MultilevelTree

/-- Multilevel recursive $\mathcal{H}^2$ matrix tree on index type `I` with entries in `R`:
- `leaf S` stores an explicit root/leaf matrix `S : Matrix I I R`;
- `split D U V coarse` stores a near-field block `D : Matrix I I R`, prolongation/restriction
  cluster transfer operators `U : Matrix I J R` and `V : Matrix J I R`, and a coarse-level
  $\mathcal{H}^2$ matrix `coarse : H2Mat R J`. -/
inductive H2Mat (R : Type u) : Type u → Type (u + 1)
  | leaf {I : Type u} (S : Matrix I I R) : H2Mat R I
  | split {I J : Type u} [Fintype J] [DecidableEq J]
      (D : Matrix I I R) (U : Matrix I J R) (V : Matrix J I R) (coarse : H2Mat R J) : H2Mat R I

namespace H2Mat

/-- Assemble a multilevel $\mathcal{H}^2$ matrix tree into its dense matrix representation. -/
def toMatrix {R : Type u} [Semiring R] : {I : Type u} → H2Mat R I → Matrix I I R
  | _, .leaf S => S
  | _, @split _ _ _ _ _ D U V coarse => D + U * coarse.toMatrix * V

@[simp, grind =] theorem toMatrix_leaf {R I : Type u} [Semiring R] (S : Matrix I I R) :
    (H2Mat.leaf S).toMatrix = S := rfl

@[simp, grind =] theorem toMatrix_split {R I J : Type u} [Fintype J] [DecidableEq J] [Semiring R]
    (D : Matrix I I R) (U : Matrix I J R) (V : Matrix J I R) (coarse : H2Mat R J) :
    (H2Mat.split D U V coarse).toMatrix = D + U * coarse.toMatrix * V := rfl

/-- Rewrite `(H2Mat.split D U V coarse).toMatrix` into `Matrix.h2OneLevelMatrix`. -/
theorem toMatrix_split_eq_h2OneLevelMatrix {R I J : Type u} [Fintype J] [DecidableEq J]
    [Semiring R] (D : Matrix I I R) (U : Matrix I J R) (V : Matrix J I R) (coarse : H2Mat R J) :
    (H2Mat.split D U V coarse).toMatrix = h2OneLevelMatrix D U coarse.toMatrix V := rfl

/-- Number of hierarchical split levels in a `Matrix.H2Mat` tree (`0` for a leaf). -/
def depth {R : Type u} : {I : Type u} → H2Mat R I → ℕ
  | _, .leaf _ => 0
  | _, @split _ _ _ _ _ _ _ _ coarse => coarse.depth + 1

@[simp, grind =] theorem depth_leaf {R I : Type u} (S : Matrix I I R) :
    (H2Mat.leaf S).depth = 0 := rfl

@[simp, grind =] theorem depth_split {R I J : Type u} [Fintype J] [DecidableEq J]
    (D : Matrix I I R) (U : Matrix I J R) (V : Matrix J I R) (coarse : H2Mat R J) :
    (H2Mat.split D U V coarse).depth = coarse.depth + 1 := rfl

/-- Hierarchical matrix-vector downward sweep on `H2Mat R I`: evaluates `S *ᵥ x` at a leaf and
recursively computes `D *ᵥ x + U *ᵥ coarse.downwardSweep (V *ᵥ x)` at each split node. -/
def downwardSweep {R : Type u} [Semiring R] :
    {I : Type u} → [Fintype I] → H2Mat R I → (I → R) → (I → R)
  | _, _, .leaf S, x => S *ᵥ x
  | _, _, @split _ _ _ _ _ D U V coarse, x => D *ᵥ x + U *ᵥ coarse.downwardSweep (V *ᵥ x)

@[simp, grind =] theorem downwardSweep_leaf {R I : Type u} [Fintype I] [Semiring R]
    (S : Matrix I I R) (x : I → R) :
    (H2Mat.leaf S).downwardSweep x = S *ᵥ x := rfl

@[simp, grind =] theorem downwardSweep_split {R I J : Type u} [Fintype I] [Fintype J]
    [DecidableEq J] [Semiring R] (D : Matrix I I R) (U : Matrix I J R) (V : Matrix J I R)
    (coarse : H2Mat R J) (x : I → R) :
    (H2Mat.split D U V coarse).downwardSweep x =
      D *ᵥ x + U *ᵥ coarse.downwardSweep (V *ᵥ x) := rfl

/-- **Correctness of the multilevel $\mathcal{H}^2$ downward sweep**: for every hierarchical
matrix tree `h : H2Mat R I` and vector `x : I → R`, `h.downwardSweep x = h.toMatrix *ᵥ x`. -/
theorem downwardSweep_eq_toMatrix_mulVec {R : Type u} [Semiring R] :
    {I : Type u} → [Fintype I] → (h : H2Mat R I) → (x : I → R) →
      h.downwardSweep x = h.toMatrix *ᵥ x
  | _, _, .leaf _, _ => rfl
  | _, _, @split _ _ _ _ _ D U V coarse, x => by
    rw [downwardSweep_split, toMatrix_split, downwardSweep_eq_toMatrix_mulVec coarse,
      add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

end H2Mat

end MultilevelTree

/-! ### 3. Hierarchical Petrov–Galerkin coarsening, symmetry, and SPD inheritance -/

section HierarchicalCoarsening

/-- Petrov–Galerkin coarsening preserves `Matrix.h2OneLevelMatrix` structure unconditionally:
`amgCoarseMatrix R_op (h2OneLevelMatrix D U S V) P =
h2OneLevelMatrix (R_op * D * P) (R_op * U) S (V * P)`. -/
theorem amgCoarseMatrix_h2OneLevelMatrix {I K J₁ J₂ R : Type*} [Fintype I] [Fintype J₁]
    [Fintype J₂] [Semiring R] (R_op : Matrix K I R) (D : Matrix I I R) (U : Matrix I J₁ R)
    (S : Matrix J₁ J₂ R) (V : Matrix J₂ I R) (P : Matrix I K R) :
    amgCoarseMatrix R_op (h2OneLevelMatrix D U S V) P =
      h2OneLevelMatrix (R_op * D * P) (R_op * U) S (V * P) := by
  simp only [amgCoarseMatrix_def, h2OneLevelMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

/-- Expanded Petrov–Galerkin formula for a one-level $\mathcal{H}^2$ matrix:
`amgCoarseMatrix R_op (D + U * S * V) P = R_op * D * P + (R_op * U) * S * (V * P)`. -/
theorem amgCoarseMatrix_h2OneLevel {I K J₁ J₂ R : Type*} [Fintype I] [Fintype J₁]
    [Fintype J₂] [Semiring R] (R_op : Matrix K I R) (D : Matrix I I R) (U : Matrix I J₁ R)
    (S : Matrix J₁ J₂ R) (V : Matrix J₂ I R) (P : Matrix I K R) :
    amgCoarseMatrix R_op (D + U * S * V) P = R_op * D * P + (R_op * U) * S * (V * P) :=
  amgCoarseMatrix_h2OneLevelMatrix R_op D U S V P

/-- **Algebraic core of $\mathcal{H}^2$-MG (Petrov–Galerkin isometric reduction)**: whenever `U`
is a left isometry (`Uᵀ * U = 1`) and `V` is a right isometry (`V * Vᵀ = 1`), coarse-grid
restriction by `Uᵀ` and prolongation by `Vᵀ` collapses the far-field coupling directly to `S`:
`amgCoarseMatrix Uᵀ (D + U * S * V) Vᵀ = Uᵀ * D * Vᵀ + S`. -/
theorem h2Coarse_eq_add_of_isometry {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Semiring R] (D : Matrix I I R) {U : Matrix I J R} (S : Matrix J J R) {V : Matrix J I R}
    (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1) :
    amgCoarseMatrix Uᵀ (D + U * S * V) Vᵀ = Uᵀ * D * Vᵀ + S := by
  rw [amgCoarseMatrix_h2OneLevel]
  have hmul : Uᵀ * U * S * (V * Vᵀ) = S := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using congr_arg ((Uᵀ * D * Vᵀ) + ·) hmul

/-- **Symmetric $\mathcal{H}^2$-MG isometric reduction**: whenever `Uᵀ * U = 1`, Galerkin
coarsening of `D + U * S * Uᵀ` by `U` collapses the far-field coupling to `S`:
`amgCoarseMatrix Uᵀ (D + U * S * Uᵀ) U = Uᵀ * D * U + S`. -/
theorem h2Coarse_symm_eq_add_of_isometry {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Semiring R] (D : Matrix I I R) {U : Matrix I J R} (S : Matrix J J R) (hU : Uᵀ * U = 1) :
    amgCoarseMatrix Uᵀ (D + U * S * Uᵀ) U = Uᵀ * D * U + S := by
  rw [amgCoarseMatrix_h2OneLevel]
  have hmul : Uᵀ * U * S * (Uᵀ * U) = S := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using congr_arg ((Uᵀ * D * U) + ·) hmul

/-- Conjugate-transpose Petrov–Galerkin isometric reduction: whenever `Uᴴ * U = 1` and
`V * Vᴴ = 1`, `amgCoarseMatrix Uᴴ (D + U * S * V) Vᴴ = Uᴴ * D * Vᴴ + S`. -/
theorem h2Coarse_eq_add_of_conjTranspose_isometry {I J R : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Semiring R] [Star R] (D : Matrix I I R) {U : Matrix I J R}
    (S : Matrix J J R) {V : Matrix J I R} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    amgCoarseMatrix Uᴴ (D + U * S * V) Vᴴ = Uᴴ * D * Vᴴ + S := by
  rw [amgCoarseMatrix_h2OneLevel]
  have hmul : Uᴴ * U * S * (V * Vᴴ) = S := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using congr_arg ((Uᴴ * D * Vᴴ) + ·) hmul

/-- Conjugate-transpose Galerkin isometric reduction: whenever `Uᴴ * U = 1`,
`amgCoarseMatrix Uᴴ (D + U * S * Uᴴ) U = Uᴴ * D * U + S`. -/
theorem h2Coarse_hermitian_eq_add_of_isometry {I J R : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Semiring R] [StarRing R] (D : Matrix I I R) {U : Matrix I J R}
    (S : Matrix J J R) (hU : Uᴴ * U = 1) :
    amgCoarseMatrix Uᴴ (D + U * S * Uᴴ) U = Uᴴ * D * U + S := by
  rw [amgCoarseMatrix_h2OneLevel]
  have hmul : Uᴴ * U * S * (Uᴴ * U) = S := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using congr_arg ((Uᴴ * D * U) + ·) hmul

/-- One-level isometric coarsening on `H2Mat.split`: if `U₁ᵀ * U₁ = 1` and `V₁ * V₁ᵀ = 1`, then
coarsening `(H2Mat.split D₁ U₁ V₁ coarse).toMatrix` absorbs `U₁ᵀ * D₁ * V₁ᵀ` into
`coarse.toMatrix`. -/
theorem amgCoarseMatrix_toMatrix_split {R I₁ J₁ : Type u} [Fintype I₁] [Fintype J₁]
    [DecidableEq J₁] [Semiring R] (D₁ : Matrix I₁ I₁ R) {U₁ : Matrix I₁ J₁ R}
    {V₁ : Matrix J₁ I₁ R} (coarse : H2Mat R J₁) (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ * V₁ᵀ = 1) :
    amgCoarseMatrix U₁ᵀ (H2Mat.split D₁ U₁ V₁ coarse).toMatrix V₁ᵀ =
      U₁ᵀ * D₁ * V₁ᵀ + coarse.toMatrix :=
  h2Coarse_eq_add_of_isometry D₁ coarse.toMatrix hU₁ hV₁

/-- **Recursive $\mathcal{H}^2$ preservation (expanded matrix form)**: coarsening a two-level
`H2Mat.split` with isometric bases `U₁ᵀ * U₁ = 1` and `V₁ * V₁ᵀ = 1` produces a one-level-shallower
$\mathcal{H}^2$ matrix whose near-field block is `U₁ᵀ * D₁ * V₁ᵀ + D₂` and whose far-field factors
`U₂, tail.toMatrix, V₂` remain untouched. -/
theorem amgCoarseMatrix_toMatrix_split_split {R I₁ J₁ J₂ : Type u} [Fintype I₁] [Fintype J₁]
    [DecidableEq J₁] [Fintype J₂] [Semiring R] (D₁ : Matrix I₁ I₁ R)
    {U₁ : Matrix I₁ J₁ R} {V₁ : Matrix J₁ I₁ R} (D₂ : Matrix J₁ J₁ R) (U₂ : Matrix J₁ J₂ R)
    (V₂ : Matrix J₂ J₁ R) (tail : H2Mat R J₂) (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ * V₁ᵀ = 1) :
    amgCoarseMatrix U₁ᵀ (D₁ + U₁ * (D₂ + U₂ * tail.toMatrix * V₂) * V₁) V₁ᵀ =
      (U₁ᵀ * D₁ * V₁ᵀ + D₂) + U₂ * tail.toMatrix * V₂ := by
  rw [h2Coarse_eq_add_of_isometry D₁ (D₂ + U₂ * tail.toMatrix * V₂) hU₁ hV₁, add_assoc]

/-- **Recursive $\mathcal{H}^2$ tree preservation**: coarsening
`H2Mat.split D₁ U₁ V₁ (H2Mat.split D₂ U₂ V₂ tail)` recovers the exact assembled matrix of
`H2Mat.split (U₁ᵀ * D₁ * V₁ᵀ + D₂) U₂ V₂ tail`, dropping tree depth by `1`. -/
theorem amgCoarseMatrix_h2Mat_split_split {R I₁ J₁ J₂ : Type u} [Fintype I₁] [Fintype J₁]
    [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Semiring R] (D₁ : Matrix I₁ I₁ R)
    {U₁ : Matrix I₁ J₁ R} {V₁ : Matrix J₁ I₁ R} (D₂ : Matrix J₁ J₁ R) (U₂ : Matrix J₁ J₂ R)
    (V₂ : Matrix J₂ J₁ R) (tail : H2Mat R J₂) (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ * V₁ᵀ = 1) :
    amgCoarseMatrix U₁ᵀ (H2Mat.split D₁ U₁ V₁ (H2Mat.split D₂ U₂ V₂ tail)).toMatrix V₁ᵀ =
      (H2Mat.split (U₁ᵀ * D₁ * V₁ᵀ + D₂) U₂ V₂ tail).toMatrix := by
  simpa only [H2Mat.toMatrix_split] using
    amgCoarseMatrix_toMatrix_split_split D₁ D₂ U₂ V₂ tail hU₁ hV₁

end HierarchicalCoarsening

section SymmetryAndPosDef

/-- **Symmetry inheritance for one-level $\mathcal{H}^2$ matrices**: if `D` and `S` are
symmetric over a commutative semiring, then `h2OneLevelMatrix D U S Uᵀ` is symmetric. -/
theorem isSymm_h2OneLevel {I J R : Type*} [Fintype J] [CommSemiring R] {D : Matrix I I R}
    {S : Matrix J J R} (hD : D.IsSymm) (hS : S.IsSymm) (U : Matrix I J R) :
    (h2OneLevelMatrix D U S Uᵀ).IsSymm := by
  rw [IsSymm, h2OneLevelMatrix_transpose, transpose_transpose, hD.eq, hS.eq]

/-- **Hermitian inheritance for one-level $\mathcal{H}^2$ matrices**: if `D` and `S` are
Hermitian, then `h2OneLevelMatrix D U S Uᴴ` is Hermitian. -/
theorem isHermitian_h2OneLevel {I J R : Type*} [Fintype J] [Semiring R] [StarRing R]
    {D : Matrix I I R} {S : Matrix J J R} (hD : D.IsHermitian) (hS : S.IsHermitian)
    (U : Matrix I J R) : (h2OneLevelMatrix D U S Uᴴ).IsHermitian := by
  rw [IsHermitian, h2OneLevelMatrix_conjTranspose, conjTranspose_conjTranspose, hD.eq, hS.eq]

/-- **SPD inheritance for one-level $\mathcal{H}^2$ matrices**: if `D` is positive definite and
`S` is positive semidefinite, then `h2OneLevelMatrix D U S Uᴴ = D + U * S * Uᴴ` is positive
definite. -/
theorem posDef_h2OneLevel_of_posDef {I J R : Type*} [Finite I] [Fintype J] [CommRing R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] {D : Matrix I I R} {S : Matrix J J R}
    (hD : D.PosDef) (hS : S.PosSemidef) (U : Matrix I J R) :
    (h2OneLevelMatrix D U S Uᴴ).PosDef := by
  rw [h2OneLevelMatrix_def]
  exact hD.add_posSemidef (hS.mul_mul_conjTranspose_same U)

/-- **Galerkin SPD inheritance for one-level $\mathcal{H}^2$ matrices**: if
`h2OneLevelMatrix D U S V` is positive definite and `P.mulVec` is injective, then its Galerkin
coarse matrix `amgCoarseMatrix Pᴴ (h2OneLevelMatrix D U S V) P` is positive definite. -/
theorem posDef_h2Coarse_of_posDef {I J₁ J₂ K R : Type*} [Fintype I] [Fintype J₁] [Fintype J₂]
    [Fintype K] [CommRing R] [PartialOrder R] [StarRing R] {D : Matrix I I R}
    {U : Matrix I J₁ R} {S : Matrix J₁ J₂ R} {V : Matrix J₂ I R}
    (hA : (h2OneLevelMatrix D U S V).PosDef) {P : Matrix I K R}
    (hP : Function.Injective P.mulVec) :
    (amgCoarseMatrix Pᴴ (h2OneLevelMatrix D U S V) P).PosDef :=
  posDef_amgCoarseMatrix hA hP

/-- **Isometric $\mathcal{H}^2$-MG SPD inheritance (conjugate-transpose form)**: if
`D + U * S * Uᴴ` is positive definite and `Uᴴ * U = 1`, then the collapsed coarse operator
`Uᴴ * D * U + S` is positive definite. -/
theorem posDef_h2Coarse_of_isometry {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [PartialOrder R] [StarRing R] {D : Matrix I I R} {U : Matrix I J R}
    {S : Matrix J J R} (hA : (D + U * S * Uᴴ).PosDef) (hU : Uᴴ * U = 1) :
    (Uᴴ * D * U + S).PosDef := by
  rw [← h2Coarse_hermitian_eq_add_of_isometry D S hU]
  exact posDef_amgCoarseMatrix hA (injective_mulVec_of_conjTranspose_mul_eq_one hU)

/-- **Isometric $\mathcal{H}^2$-MG SPD inheritance (real/trivial-star transpose form)**: if
`D + U * S * Uᵀ` is positive definite over a trivial-star ring (`ℝ`) and `Uᵀ * U = 1`, then the
collapsed coarse operator `Uᵀ * D * U + S` is positive definite. -/
theorem posDef_h2Coarse_transpose_of_isometry {I J R : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {D : Matrix I I R} {U : Matrix I J R} {S : Matrix J J R} (hA : (D + U * S * Uᵀ).PosDef)
    (hU : Uᵀ * U = 1) : (Uᵀ * D * U + S).PosDef := by
  have hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
  have hA' : (D + U * S * Uᴴ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA
  simpa only [conjTranspose_eq_transpose_of_trivial] using posDef_h2Coarse_of_isometry hA' hU'

/-- **Cluster-diagonal Galerkin SPD preservation**: if `A` is positive definite on `(Σ i, m i)`
and every cluster prolongation block `u i : Matrix (m i) (r i) R` has injective `mulVec`, then
`amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u)` is positive definite. -/
theorem posDef_amgCoarseMatrix_blockDiagonal' {ι : Type*} {m r : ι → Type*} [DecidableEq ι]
    [Fintype ι] [∀ i, Fintype (m i)] [∀ i, Fintype (r i)] {R : Type*} [CommRing R]
    [PartialOrder R] [StarRing R] {A : Matrix (Σ i, m i) (Σ i, m i) R} (hA : A.PosDef)
    {u : ∀ i, Matrix (m i) (r i) R} (hu : ∀ i, Function.Injective (u i).mulVec) :
    (amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u)).PosDef :=
  posDef_amgCoarseMatrix hA (injective_mulVec_blockDiagonal' hu)

/-- **Block-diagonal cluster two-grid energy contraction**: for positive-definite `A` on
`Σ i, m i` and cluster-wise column-injective `u`, the Galerkin coarse-grid error propagator
with `P = Matrix.blockDiagonal' u` does not increase `Matrix.energyQuad A`. -/
theorem PosDef.energyQuad_amgErrorPropagation_blockDiagonal'_le {ι : Type*} {m r : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)] {K : Type*} [Field K] [LinearOrder K]
    [StarRing K] [TrivialStar K] [IsStrictOrderedRing K] {A : Matrix (Σ i, m i) (Σ i, m i) K}
    (hA : A.PosDef) {u : ∀ i, Matrix (m i) (r i) K}
    (hu : ∀ i, Function.Injective (u i).mulVec) (e : (Σ i, m i) → K) :
    energyQuad A (amgErrorPropagation (blockDiagonal' u)ᵀ A (blockDiagonal' u) *ᵥ e) ≤
      energyQuad A e :=
  hA.energyQuad_amgErrorPropagation_le (injective_mulVec_blockDiagonal' hu) e

end SymmetryAndPosDef

/-! ### 4. Nontrivial positive and negative witnesses over `ℝ` -/

section Witnesses

private lemma posDef_one_real {I : Type*} [Finite I] [DecidableEq I] :
    (1 : Matrix I I ℝ).PosDef := by
  let _ : Fintype I := Fintype.ofFinite I
  exact PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ by
    rw [one_mulVec, dotProduct]
    have hex : ∃ i : I, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hnonneg : ∀ i : I, 0 ≤ star (x i) * x i := fun i ↦ by
      simp only [star_trivial]
      exact mul_self_nonneg (x i)
    have hpos : 0 < star (x i₀) * x i₀ := by
      simp only [star_trivial]
      exact mul_self_pos.mpr hi₀
    exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- **Positive witness for $\mathcal{H}^2$-MG coarsening on `Fin 2 × Fin 2` → `Fin 2 × Fin 1`**:
with two clusters of size `2`, orthonormal cluster bases `u i = (1, 0)ᵀ`, `U = blockDiagonal' u`,
near-field `D = 1`, and coupled SPD far-field `S = [[2, 1], [1, 2]]`, the assembled matrix
`A = D + U * S * Uᵀ` is SPD, `Uᵀ * U = 1`, the Galerkin coarse operator equals `Uᵀ * D * U + S`
and is SPD, and the coarse dimension `2` is strictly smaller than the fine dimension `4`. -/
theorem exists_h2Coarse_blockDiagonal'_posDef_witness :
    ∃ (u : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)
      (S : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ),
      let U := blockDiagonal' u
      let A := h2OneLevelMatrix D U S Uᵀ
      Uᵀ * U = 1 ∧ A.PosDef ∧ S ≠ 0 ∧
        amgCoarseMatrix Uᵀ A U = Uᵀ * D * U + S ∧
        (amgCoarseMatrix Uᵀ A U).PosDef ∧
        Fintype.card (Σ _ : Fin 2, Fin 1) < Fintype.card (Σ _ : Fin 2, Fin 2) := by
  let u : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦
    Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let D : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := 1
  let S : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun a b ↦ if a = b then 2 else 1
  have hu : ∀ i, (u i)ᵀ * u i = 1 := fun i ↦ by
    ext j k
    fin_cases j; fin_cases k
    simp [u, Matrix.mul_apply]
  have hU_orth : (blockDiagonal' u)ᵀ * blockDiagonal' u = 1 :=
    (transpose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff u).mpr hu
  have hD : D.PosDef := posDef_one_real
  have hS_symm : S.IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, star_trivial, S, Matrix.of_apply, eq_comm]
  have hS : S.PosDef := PosDef.of_dotProduct_mulVec_pos hS_symm fun x hx ↦ by
    have h01 : (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1) ≠ ⟨1, 0⟩ := by decide
    have hsum : star x ⬝ᵥ (S *ᵥ x) =
        x ⟨0, 0⟩ * x ⟨0, 0⟩ + x ⟨1, 0⟩ * x ⟨1, 0⟩ +
          (x ⟨0, 0⟩ + x ⟨1, 0⟩) * (x ⟨0, 0⟩ + x ⟨1, 0⟩) := by
      simp only [dotProduct, mulVec, star_trivial, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fin.sum_univ_two, Fin.sum_univ_one, S, Matrix.of_apply, h01, h01.symm, ↓reduceIte]
      ring
    have hne : x ⟨0, 0⟩ ≠ 0 ∨ x ⟨1, 0⟩ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> [exact h.1; exact h.2])
    rw [hsum]
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x ⟨1, 0⟩),
        mul_self_nonneg (x ⟨0, 0⟩ + x ⟨1, 0⟩)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x ⟨0, 0⟩),
        mul_self_nonneg (x ⟨0, 0⟩ + x ⟨1, 0⟩)]
  have hA : (h2OneLevelMatrix D (blockDiagonal' u) S (blockDiagonal' u)ᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posDef_h2OneLevel_of_posDef hD hS.posSemidef (blockDiagonal' u)
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 ⟨0, 0⟩) ⟨0, 0⟩
    simp [S] at h00
  have hCoarseEq :
      amgCoarseMatrix (blockDiagonal' u)ᵀ
        (h2OneLevelMatrix D (blockDiagonal' u) S (blockDiagonal' u)ᵀ) (blockDiagonal' u) =
        (blockDiagonal' u)ᵀ * D * blockDiagonal' u + S :=
    h2Coarse_symm_eq_add_of_isometry D S hU_orth
  have hCoarsePD :
      (amgCoarseMatrix (blockDiagonal' u)ᵀ
        (h2OneLevelMatrix D (blockDiagonal' u) S (blockDiagonal' u)ᵀ)
        (blockDiagonal' u)).PosDef := by
    rw [hCoarseEq]
    exact posDef_h2Coarse_transpose_of_isometry hA hU_orth
  refine ⟨u, D, S, hU_orth, hA, hS_ne, hCoarseEq, hCoarsePD, ?_⟩
  simp [Fintype.card_sigma]

/-- **Depth-2 multilevel `H2Mat` witness on `Fin 4` → `Fin 2` → `Fin 1`**: downward sweep agrees
with `toMatrix *ᵥ x`, and isometric coarsening reduces tree depth from `2` to `1` while preserving
exact $\mathcal{H}^2$ structure. -/
theorem exists_h2Mat_depth_two_coarsen_witness :
    ∃ (D₁ : Matrix (Fin 4) (Fin 4) ℝ) (U₁ : Matrix (Fin 4) (Fin 2) ℝ)
      (D₂ : Matrix (Fin 2) (Fin 2) ℝ) (U₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (S₃ : Matrix (Fin 1) (Fin 1) ℝ),
      let tail := H2Mat.leaf S₃
      let coarse := H2Mat.split D₂ U₂ U₂ᵀ tail
      let tree := H2Mat.split D₁ U₁ U₁ᵀ coarse
      let reduced := H2Mat.split (U₁ᵀ * D₁ * U₁ + D₂) U₂ U₂ᵀ tail
      tree.depth = 2 ∧ reduced.depth = 1 ∧
        (∀ x : Fin 4 → ℝ, tree.downwardSweep x = tree.toMatrix *ᵥ x) ∧
        amgCoarseMatrix U₁ᵀ tree.toMatrix U₁ = reduced.toMatrix := by
  let D₁ : Matrix (Fin 4) (Fin 4) ℝ := 1
  let U₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let D₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let S₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hU₁T : U₁ᵀ * (U₁ᵀ)ᵀ = 1 := by simpa only [transpose_transpose] using hU₁
  refine ⟨D₁, U₁, D₂, U₂, S₃, rfl, rfl,
    fun x ↦ (H2Mat.split D₁ U₁ U₁ᵀ _).downwardSweep_eq_toMatrix_mulVec x,
    amgCoarseMatrix_h2Mat_split_split D₁ D₂ U₂ U₂ᵀ (H2Mat.leaf S₃) hU₁ hU₁T⟩

/-- **Negative witness (a) — non-isometric transfer fails exact `S` collapse**: for `U = (1, 1)ᵀ`
(`Uᵀ * U = 2 ≠ 1`), `amgCoarseMatrix Uᵀ (D + U * S * Uᵀ) U ≠ Uᵀ * D * U + S`. -/
theorem exists_nonIsometry_amgCoarseMatrix_ne :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ)
      (S : Matrix (Fin 1) (Fin 1) ℝ),
      Uᵀ * U ≠ 1 ∧ amgCoarseMatrix Uᵀ (D + U * S * Uᵀ) U ≠ Uᵀ * D * U + S := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨D, U, S, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [U, Matrix.mul_apply] at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [amgCoarseMatrix_def, D, U, S, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

/-- **Negative witness (b) — rank-deficient cluster block breaks SPD of `amgCoarseMatrix`**:
for `A = 1` on `Fin 2 × Fin 2` (SPD) and `u 0 = (1, 0)ᵀ` (injective), `u 1 = 0` (not injective),
`blockDiagonal' u` fails injectivity and `amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u)`
fails `PosDef`. -/
theorem exists_blockDiagonal'_not_injective_not_posDef :
    ∃ (A : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)
      (u : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Function.Injective (u 0).mulVec ∧ ¬ Function.Injective (u 1).mulVec ∧
        ¬ Function.Injective (blockDiagonal' u).mulVec ∧
        ¬ (amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u)).PosDef := by
  let A : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := 1
  let u : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦
    if i = 0 then Matrix.of fun r _ ↦ if r = 0 then 1 else 0 else 0
  have hu0 : Function.Injective (u 0).mulVec := fun x y hxy ↦ by
    ext j
    fin_cases j
    simpa [u, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hxy 0
  have hu1 : ¬ Function.Injective (u 1).mulVec := fun h ↦ by
    have hzero : (u 1).mulVec ![1] = (u 1).mulVec ![0] := by
      ext r
      simp [u, mulVec]
    have h10 := congr_fun (h hzero) 0
    norm_num at h10
  have hU_not_inj : ¬ Function.Injective (blockDiagonal' u).mulVec := fun h ↦
    hu1 ((injective_mulVec_blockDiagonal'_iff u).mp h 1)
  have hNotPD : ¬ (amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u)).PosDef := by
    intro hPD
    let v : (Σ _ : Fin 2, Fin 1) → ℝ := fun ⟨i, _⟩ ↦ if i = 1 then 1 else 0
    have hv : v ≠ 0 := fun hv0 ↦ by
      have h10 := congr_fun hv0 ⟨1, 0⟩
      simp [v] at h10
    have hpos := hPD.dotProduct_mulVec_pos hv
    have hUv : blockDiagonal' u *ᵥ v = 0 := by
      ext ⟨i, r⟩
      rw [blockDiagonal'_mulVec]
      fin_cases i
      · simp [v, mulVec, dotProduct]
      · simp [u, mulVec]
    have hmul0 : amgCoarseMatrix (blockDiagonal' u)ᴴ A (blockDiagonal' u) *ᵥ v = 0 := by
      rw [amgCoarseMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hUv,
        mulVec_zero, mulVec_zero]
    rw [hmul0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨A, u, posDef_one_real, hu0, hu1, hU_not_inj, hNotPD⟩

end Witnesses

end Matrix
