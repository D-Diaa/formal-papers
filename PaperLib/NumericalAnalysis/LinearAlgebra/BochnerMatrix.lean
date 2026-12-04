/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrices over Inner Product Spaces, Thin SVD, and Pseudoinverse Cross Interpolation

Linear algebra, $\ell_2(H)$ Frobenius geometry, thin SVD, canonical Moore–Penrose pseudoinverse,
one-sided cross interpolation, and Eckart–Young–Mirsky optimality for `Matrix m n H` over an
arbitrary (possibly infinite-dimensional, not necessarily complete) inner product space `H`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Matrix.bochnerLeftMul`, `Matrix.bochnerRightMul`, `Matrix.rowSelectMatrix`,
  `Matrix.bochnerVecInner`, `Matrix.bochnerNorm`, `Matrix.bochnerAdjointVec`,
  `Matrix.bochnerAdjointMul`, `Matrix.IsBochnerOrthonormalCols`, `Matrix.bochnerColSpan`,
  `Matrix.bochnerColRank`, `Matrix.bochnerRowRank`.
- `Matrix.BochnerThinSVD`, `Matrix.canonicalBochnerThinSVD`, `Matrix.bochnerSingularValues`,
  `Matrix.bochnerPinv`, `Matrix.bochnerPinvMul`, `Matrix.BochnerThinSVD.trunc`,
  `Matrix.bochnerLpWitness`.

## Main results

- `Matrix.bochnerLeftMul_mul`, `Matrix.bochnerRightMul_mul`,
  `Matrix.bochnerRightMul_bochnerLeftMul`, `Matrix.bochnerLeftMul_rowSelectMatrix`,
  `Matrix.bochnerRightMul_transpose_rowSelectMatrix`, `Matrix.bochnerNorm_eq_frobenius_norm`,
  `Matrix.posSemidef_bochnerAdjointMul_self`,
  `Matrix.IsBochnerOrthonormalCols.bochnerNorm_bochnerRightMul`,
  `Matrix.sq_bochnerNorm_sub_bochnerRightMul_proj`.
- `Matrix.nonempty_bochnerThinSVD`, `Matrix.BochnerThinSVD.σ_eq_bochnerSingularValues`,
  `Matrix.BochnerThinSVD.bochnerPinvMul_eq`, `Matrix.bochnerRightMul_bochnerPinvMul_self`,
  `Matrix.bochnerAdjointMul_sub_bochnerRightMul_bochnerPinvMul`,
  `Matrix.bochnerPinvMul_eq_pinv_mul`.
- `Matrix.exists_finset_bochnerRightMul_eq`, `Matrix.exists_fin_colSelect_bochnerRightMul_eq`,
  `Matrix.bochnerColRank_bochnerLeftMul_bochnerRightMul_le`, `Matrix.bochnerColRank_submatrix_le`,
  `PaperLib.Matrix.bochnerColRank_bochnerRightMul_le_rank`,
  `PaperLib.Matrix.bochnerColRank_trunc_eq_min`,
  `Matrix.eq_bochnerRightMul_bochnerPinvMul_submatrix_iff`,
  `Matrix.sum_sq_bochnerSingularValues_le_sq_bochnerNorm_sub_of_colRank_le`.
- `Matrix.bochnerColRank_bochnerLpWitness`, `Matrix.bochnerRowRank_bochnerLpWitness`,
  `Matrix.bochnerColRank_ne_bochnerRowRank_bochnerLpWitness`,
  `Matrix.exists_bochnerColRank_ne_bochnerRowRank_lp`, `Matrix.bochnerLpWitness_cross_eq`,
  `Matrix.bochnerLpWitness_cross_ne`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, Chapters 2 and 5, ISBN 978-1-4214-0794-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2012, Chapters 2 and 7, doi:10.1017/cbo9781139020411.

## Tags

Bochner matrix, inner product space, thin SVD, Moore–Penrose pseudoinverse, cross interpolation,
Eckart–Young–Mirsky
-/

public section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Module-matrix bilinear actions and row/column selection -/

section ModuleActions

/-- Left scalar-matrix module product `(B · A)_{i, j} = ∑ s, B i s • A s j`. -/
@[expose] def bochnerLeftMul {k m n R M : Type*} [Fintype m] [Semiring R] [AddCommMonoid M]
    [Module R M] (B : Matrix k m R) (A : Matrix m n M) : Matrix k n M :=
  Matrix.of fun i j ↦ ∑ s : m, B i s • A s j

/-- Right scalar-matrix module product `(A · C)_{i, j} = ∑ s, C s j • A i s`. -/
@[expose] def bochnerRightMul {m n l R M : Type*} [Fintype n] [Semiring R] [AddCommMonoid M]
    [Module R M] (A : Matrix m n M) (C : Matrix n l R) : Matrix m l M :=
  Matrix.of fun i j ↦ ∑ s : n, C s j • A i s

/-- The row-selection matrix `(1 : Matrix m m R).submatrix f id : Matrix p m R` for `f : p → m`. -/
@[expose] def rowSelectMatrix (R : Type*) {p m : Type*} [DecidableEq m] [Zero R] [One R]
    (f : p → m) : Matrix p m R :=
  (1 : Matrix m m R).submatrix f id

theorem rowSelectMatrix_def (R : Type*) {p m : Type*} [DecidableEq m] [Zero R] [One R]
    (f : p → m) : rowSelectMatrix R f = (1 : Matrix m m R).submatrix f id := rfl

@[simp, grind =] theorem rowSelectMatrix_apply (R : Type*) {p m : Type*} [DecidableEq m] [Zero R]
    [One R] (f : p → m) (i : p) (j : m) : rowSelectMatrix R f i j = if f i = j then 1 else 0 := by
  simp [rowSelectMatrix, Matrix.one_apply]

section LeftSemiring

variable {k l m n p q R M : Type*} [Fintype m] [Semiring R] [AddCommMonoid M] [Module R M]
  (B B₁ B₂ : Matrix k m R) (A A₁ A₂ : Matrix m n M)

theorem bochnerLeftMul_def : bochnerLeftMul B A = Matrix.of fun i j ↦ ∑ s : m, B i s • A s j := rfl

@[simp, grind =] theorem bochnerLeftMul_apply (i : k) (j : n) :
    bochnerLeftMul B A i j = ∑ s : m, B i s • A s j := rfl

@[simp, grind =] theorem zero_bochnerLeftMul : bochnerLeftMul (0 : Matrix k m R) A = 0 := by
  ext; simp

@[simp, grind =] theorem bochnerLeftMul_zero : bochnerLeftMul B (0 : Matrix m n M) = 0 := by
  ext; simp

@[simp, grind =] theorem one_bochnerLeftMul [DecidableEq m] :
    bochnerLeftMul (1 : Matrix m m R) A = A := by ext i j; simp [Matrix.one_apply]

theorem add_bochnerLeftMul : bochnerLeftMul (B₁ + B₂) A =
    bochnerLeftMul B₁ A + bochnerLeftMul B₂ A := by ext i j; simp [add_smul, Finset.sum_add_distrib]

theorem bochnerLeftMul_add : bochnerLeftMul B (A₁ + A₂) =
    bochnerLeftMul B A₁ + bochnerLeftMul B A₂ := by ext i j; simp [smul_add, Finset.sum_add_distrib]

theorem smul_bochnerLeftMul {S : Type*} [SMul S R] [DistribSMul S M] [IsScalarTower S R M]
    (c : S) : bochnerLeftMul (c • B) A = c • bochnerLeftMul B A := by
  ext i j; simp [smul_assoc, Finset.smul_sum]

theorem bochnerLeftMul_smul {S : Type*} [DistribSMul S M] [SMulCommClass R S M] (c : S) :
    bochnerLeftMul B (c • A) = c • bochnerLeftMul B A := by
  ext i j; simp only [bochnerLeftMul_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ smul_comm (B i s) c (A s j)

/-- Left scalar-matrix multiplication is associative over any semiring `R`. -/
theorem bochnerLeftMul_mul [Fintype l] (M₁ : Matrix k l R) (M₂ : Matrix l m R) :
    bochnerLeftMul (M₁ * M₂) A = bochnerLeftMul M₁ (bochnerLeftMul M₂ A) := by
  ext i j; simp only [bochnerLeftMul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]; exact Finset.sum_comm

theorem transpose_bochnerLeftMul : (bochnerLeftMul B A)ᵀ = bochnerRightMul Aᵀ Bᵀ := rfl

theorem submatrix_bochnerLeftMul (f : p → k) (g : q → n) :
    (bochnerLeftMul B A).submatrix f g = bochnerLeftMul (B.submatrix f id) (A.submatrix id g) := rfl

/-- Left-multiplying by `rowSelectMatrix R f` extracts rows along `f`. -/
@[simp, grind =] theorem bochnerLeftMul_rowSelectMatrix [DecidableEq m] (f : p → m) :
    bochnerLeftMul (rowSelectMatrix R f) A = A.submatrix f id := by
  ext i j; simp [rowSelectMatrix_apply]

theorem bochnerLeftMul_eq_mul (A' : Matrix m n R) : bochnerLeftMul B A' = B * A' := by
  ext i j; simp [Matrix.mul_apply]

end LeftSemiring

section RightSemiring

variable {l m n p q R M : Type*} [Fintype n] [Semiring R] [AddCommMonoid M] [Module R M]
  (A A₁ A₂ : Matrix m n M) (C C₁ C₂ : Matrix n l R)

theorem bochnerRightMul_def :
    bochnerRightMul A C = Matrix.of fun i j ↦ ∑ s : n, C s j • A i s := rfl

@[simp, grind =] theorem bochnerRightMul_apply (i : m) (j : l) :
    bochnerRightMul A C i j = ∑ s : n, C s j • A i s := rfl

theorem transpose_bochnerRightMul : (bochnerRightMul A C)ᵀ = bochnerLeftMul Cᵀ Aᵀ := rfl

@[simp, grind =] theorem zero_bochnerRightMul : bochnerRightMul (0 : Matrix m n M) C = 0 := by
  ext; simp

@[simp, grind =] theorem bochnerRightMul_zero : bochnerRightMul A (0 : Matrix n l R) = 0 := by
  ext; simp

@[simp, grind =] theorem bochnerRightMul_one [DecidableEq n] :
    bochnerRightMul A (1 : Matrix n n R) = A := by ext i j; simp [Matrix.one_apply]

theorem add_bochnerRightMul : bochnerRightMul (A₁ + A₂) C =
    bochnerRightMul A₁ C + bochnerRightMul A₂ C := transpose_inj.mp (bochnerLeftMul_add Cᵀ A₁ᵀ A₂ᵀ)

theorem bochnerRightMul_add : bochnerRightMul A (C₁ + C₂) =
    bochnerRightMul A C₁ + bochnerRightMul A C₂ := transpose_inj.mp (add_bochnerLeftMul C₁ᵀ C₂ᵀ Aᵀ)

theorem smul_bochnerRightMul {S : Type*} [DistribSMul S M] [SMulCommClass R S M] (c : S) :
    bochnerRightMul (c • A) C = c • bochnerRightMul A C :=
  transpose_inj.mp (bochnerLeftMul_smul Cᵀ Aᵀ c)

theorem bochnerRightMul_smul {S : Type*} [SMul S R] [DistribSMul S M] [IsScalarTower S R M]
    (c : S) : bochnerRightMul A (c • C) = c • bochnerRightMul A C :=
  transpose_inj.mp (smul_bochnerLeftMul Cᵀ Aᵀ c)

theorem submatrix_bochnerRightMul (f : p → m) (g : q → l) : (bochnerRightMul A C).submatrix f g =
    bochnerRightMul (A.submatrix f id) (C.submatrix id g) := rfl

private lemma submatrix_bochnerRightMul_equiv {n' : Type*} [Fintype n'] (f : p → m) (e : n' ≃ n)
    (g : q → l) :
    bochnerRightMul (A.submatrix f e) (C.submatrix e g) = (bochnerRightMul A C).submatrix f g := by
  ext i j; exact e.sum_comp fun s ↦ C s (g j) • A (f i) s

/-- Right-multiplying by `(rowSelectMatrix R g)ᵀ` extracts columns along `g`. -/
@[simp, grind =] theorem bochnerRightMul_transpose_rowSelectMatrix [DecidableEq n] (g : q → n) :
    bochnerRightMul A (rowSelectMatrix R g)ᵀ = A.submatrix id g :=
  transpose_inj.mp (bochnerLeftMul_rowSelectMatrix Aᵀ g)

end RightSemiring

section SemiringGroup

variable {k l m n R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  (B : Matrix k m R) (A A₁ A₂ : Matrix m n M) (C : Matrix n l R)

theorem bochnerLeftMul_sub [Fintype m] : bochnerLeftMul B (A₁ - A₂) =
    bochnerLeftMul B A₁ - bochnerLeftMul B A₂ := by ext i j; simp [smul_sub, Finset.sum_sub_distrib]

@[simp, grind =] theorem bochnerLeftMul_neg [Fintype m] :
    bochnerLeftMul B (-A) = -bochnerLeftMul B A := by ext; simp

theorem sub_bochnerRightMul [Fintype n] : bochnerRightMul (A₁ - A₂) C =
    bochnerRightMul A₁ C - bochnerRightMul A₂ C := transpose_inj.mp (bochnerLeftMul_sub Cᵀ A₁ᵀ A₂ᵀ)

@[simp, grind =] theorem neg_bochnerRightMul [Fintype n] :
    bochnerRightMul (-A) C = -bochnerRightMul A C := by ext; simp

end SemiringGroup

section RingGroup

variable {k l m n R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (B B₁ B₂ : Matrix k m R) (A : Matrix m n M) (C C₁ C₂ : Matrix n l R)

theorem sub_bochnerLeftMul [Fintype m] : bochnerLeftMul (B₁ - B₂) A =
    bochnerLeftMul B₁ A - bochnerLeftMul B₂ A := by ext i j; simp [sub_smul, Finset.sum_sub_distrib]

@[simp, grind =] theorem neg_bochnerLeftMul [Fintype m] :
    bochnerLeftMul (-B) A = -bochnerLeftMul B A := by ext; simp

theorem bochnerRightMul_sub [Fintype n] : bochnerRightMul A (C₁ - C₂) =
    bochnerRightMul A C₁ - bochnerRightMul A C₂ := transpose_inj.mp (sub_bochnerLeftMul C₁ᵀ C₂ᵀ Aᵀ)

@[simp, grind =] theorem bochnerRightMul_neg [Fintype n] :
    bochnerRightMul A (-C) = -bochnerRightMul A C := by ext; simp

end RingGroup

section CommSemiring

variable {k l m n q R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring `R`, right scalar-matrix multiplication is associative. -/
theorem bochnerRightMul_mul [Fintype n] [Fintype l] (A : Matrix m n M) (C₁ : Matrix n l R)
    (C₂ : Matrix l q R) :
    bochnerRightMul A (C₁ * C₂) = bochnerRightMul (bochnerRightMul A C₁) C₂ :=
  transpose_inj.mp <| by rw [transpose_bochnerRightMul, transpose_mul, bochnerLeftMul_mul]; rfl

/-- Over a commutative semiring `R`, left and right scalar-matrix actions commute. -/
theorem bochnerRightMul_bochnerLeftMul [Fintype m] [Fintype n] (B : Matrix k m R)
    (A : Matrix m n M) (C : Matrix n l R) :
    bochnerRightMul (bochnerLeftMul B A) C = bochnerLeftMul B (bochnerRightMul A C) := by
  ext i j; simp only [bochnerLeftMul_apply, bochnerRightMul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem bochnerRightMul_eq_mul [Fintype n] (A : Matrix m n R) (C : Matrix n l R) :
    bochnerRightMul A C = A * C := by ext i j; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end CommSemiring

end ModuleActions

/-! ### 2. `ℓ₂(H)` geometry, adjoint pairing, and orthonormal columns -/

section NormAndAdjoint

/-- The `ℓ₂(m, H)` inner product `∑ i : m, ⟪a i, b i⟫_𝕜` on `m → H`. -/
@[expose] def bochnerVecInner (𝕜 : Type*) {H m : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] (a b : m → H) : 𝕜 :=
  ∑ i : m, ⟪a i, b i⟫_𝕜

theorem bochnerVecInner_def (𝕜 : Type*) {H m : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] (a b : m → H) :
    bochnerVecInner 𝕜 a b = ∑ i : m, ⟪a i, b i⟫_𝕜 := rfl

/-- The Bochner Frobenius norm `√(∑ i, ∑ j, ‖A i j‖ ^ 2)` of `A : Matrix m n H`. -/
@[expose] noncomputable def bochnerNorm {H m n : Type*} [SeminormedAddCommGroup H] [Fintype m]
    [Fintype n] (A : Matrix m n H) : ℝ :=
  √(∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

section Seminorm

variable {H m n m' n' : Type*} [SeminormedAddCommGroup H] [Fintype m] [Fintype n]
  (A B : Matrix m n H)

theorem bochnerNorm_def : bochnerNorm A = √(∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := rfl

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `bochnerNorm A` coincides with the Frobenius norm `‖A‖`. -/
theorem bochnerNorm_eq_frobenius_norm : bochnerNorm A = ‖A‖ := by
  rw [bochnerNorm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]

theorem sq_bochnerNorm : bochnerNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem bochnerNorm_nonneg : 0 ≤ bochnerNorm A := Real.sqrt_nonneg _

@[simp, grind =] theorem bochnerNorm_zero : bochnerNorm (0 : Matrix m n H) = 0 := by
  open scoped Matrix.Norms.Frobenius in rw [bochnerNorm_eq_frobenius_norm, norm_zero]

@[simp, grind =] theorem bochnerNorm_neg : bochnerNorm (-A) = bochnerNorm A := by
  open scoped Matrix.Norms.Frobenius in simp [bochnerNorm_eq_frobenius_norm]

theorem bochnerNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 H] (c : 𝕜) :
    bochnerNorm (c • A) = ‖c‖ * bochnerNorm A := by
  open scoped Matrix.Norms.Frobenius in simp [bochnerNorm_eq_frobenius_norm, norm_smul]

@[simp, grind =] theorem bochnerNorm_transpose : bochnerNorm Aᵀ = bochnerNorm A := by
  rw [bochnerNorm_def, bochnerNorm_def, Finset.sum_comm]; rfl

theorem bochnerNorm_add_le : bochnerNorm (A + B) ≤ bochnerNorm A + bochnerNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa [← bochnerNorm_eq_frobenius_norm] using norm_add_le A B

theorem bochnerNorm_submatrix_equiv [Fintype m'] [Fintype n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    bochnerNorm (A.submatrix e₁ e₂) = bochnerNorm A := by
  rw [bochnerNorm_def, bochnerNorm_def]; congr 1
  exact (e₁.sum_comp fun i ↦ ∑ j : n', ‖A i (e₂ j)‖ ^ 2).trans
    (Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ ‖A i j‖ ^ 2)

end Seminorm

@[simp, grind =] theorem bochnerNorm_eq_zero_iff {H m n : Type*} [NormedAddCommGroup H]
    [Fintype m] [Fintype n] {A : Matrix m n H} : bochnerNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in rw [bochnerNorm_eq_frobenius_norm, norm_eq_zero]

/-- The `𝕜`-linear adjoint operator `A^* : (m → H) →ₗ[𝕜] (n → 𝕜)`. -/
@[expose] def bochnerAdjointVec (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] (A : Matrix m n H) : (m → H) →ₗ[𝕜] (n → 𝕜) where
  toFun b j := ∑ i : m, ⟪A i j, b i⟫_𝕜
  map_add' _ _ := by ext j; simp [inner_add_right, Finset.sum_add_distrib]
  map_smul' _ _ := by ext j; simp [inner_smul_right, Finset.mul_sum]

/-- Columnwise adjoint Gram product `(A^* B)_{j, l} = ∑ i : m, ⟪A i j, B i l⟫_𝕜 : Matrix n k 𝕜`. -/
@[expose] def bochnerAdjointMul (𝕜 : Type*) {H m n k : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] (A : Matrix m n H) (B : Matrix m k H) : Matrix n k 𝕜 :=
  Matrix.of fun j l ↦ ∑ i : m, ⟪A i j, B i l⟫_𝕜

/-- Column-orthonormality predicate `bochnerAdjointMul 𝕜 Q Q = 1` for `Q : Matrix m n H`. -/
@[expose] def IsBochnerOrthonormalCols (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] [DecidableEq n] (Q : Matrix m n H) : Prop :=
  bochnerAdjointMul 𝕜 Q Q = 1

section Adjoint

variable {𝕜 H k l m n p : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype m] (A : Matrix m n H) (B : Matrix m k H)

theorem bochnerAdjointVec_def (b : m → H) :
    bochnerAdjointVec 𝕜 A b = fun j ↦ bochnerVecInner 𝕜 (A.col j) b := rfl

@[simp, grind =] theorem bochnerAdjointVec_apply (b : m → H) (j : n) :
    bochnerAdjointVec 𝕜 A b j = ∑ i : m, ⟪A i j, b i⟫_𝕜 := rfl

theorem bochnerAdjointMul_def :
    bochnerAdjointMul 𝕜 A B = Matrix.of fun j l ↦ ∑ i : m, ⟪A i j, B i l⟫_𝕜 := rfl

@[simp, grind =] theorem bochnerAdjointMul_apply (j : n) (l : k) :
    bochnerAdjointMul 𝕜 A B j l = ∑ i : m, ⟪A i j, B i l⟫_𝕜 := rfl

@[simp, grind =] theorem bochnerAdjointMul_zero_left :
    bochnerAdjointMul 𝕜 (0 : Matrix m n H) B = 0 := by ext; simp

@[simp, grind =] theorem bochnerAdjointMul_zero_right :
    bochnerAdjointMul 𝕜 A (0 : Matrix m k H) = 0 := by ext; simp

private lemma bochnerAdjointMul_sub_right (B₁ B₂ : Matrix m k H) :
    bochnerAdjointMul 𝕜 A (B₁ - B₂) = bochnerAdjointMul 𝕜 A B₁ - bochnerAdjointMul 𝕜 A B₂ := by
  ext; simp [inner_sub_right, Finset.sum_sub_distrib]

private lemma bochnerAdjointMul_submatrix_equiv {m' n' k' : Type*} [Fintype m'] (e₁ : m' ≃ m)
    (e₂ : n' ≃ n) (e₃ : k' ≃ k) : bochnerAdjointMul 𝕜 (A.submatrix e₁ e₂) (B.submatrix e₁ e₃) =
      (bochnerAdjointMul 𝕜 A B).submatrix e₂ e₃ :=
  Matrix.ext fun j l ↦ e₁.sum_comp fun i ↦ ⟪A i (e₂ j), B i (e₃ l)⟫_𝕜

@[simp, grind =] theorem conjTranspose_bochnerAdjointMul :
    (bochnerAdjointMul 𝕜 A B)ᴴ = bochnerAdjointMul 𝕜 B A := by ext; simp [conjTranspose_apply]

/-- Right-linearity `bochnerAdjointMul 𝕜 A (bochnerRightMul B C) = bochnerAdjointMul 𝕜 A B * C`. -/
theorem bochnerAdjointMul_bochnerRightMul [Fintype k] (C : Matrix k l 𝕜) :
    bochnerAdjointMul 𝕜 A (bochnerRightMul B C) = bochnerAdjointMul 𝕜 A B * C := by
  ext j r; simp only [bochnerAdjointMul_apply, bochnerRightMul_apply, Matrix.mul_apply, inner_sum,
    inner_smul_right, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem bochnerAdjointMul_bochnerRightMul_left [Fintype n] (C : Matrix n l 𝕜) :
    bochnerAdjointMul 𝕜 (bochnerRightMul A C) B = Cᴴ * bochnerAdjointMul 𝕜 A B := by
  rw [← conjTranspose_inj, conjTranspose_bochnerAdjointMul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_bochnerAdjointMul, bochnerAdjointMul_bochnerRightMul]

theorem bochnerAdjointMul_bochnerLeftMul [Fintype p] (M : Matrix p m 𝕜) (B' : Matrix p k H) :
    bochnerAdjointMul 𝕜 (bochnerLeftMul M A) B' = bochnerAdjointMul 𝕜 A (bochnerLeftMul Mᴴ B') := by
  ext j l; simp only [bochnerAdjointMul_apply, bochnerLeftMul_apply, conjTranspose_apply,
    RCLike.star_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right]; rw [Finset.sum_comm]

/-- The self-Gram matrix `bochnerAdjointMul 𝕜 A A` is positive semidefinite. -/
theorem posSemidef_bochnerAdjointMul_self : (bochnerAdjointMul 𝕜 A A).PosSemidef :=
  Matrix.posSemidef_gram 𝕜 (fun j : n ↦ WithLp.toLp 2 (A.col j))

theorem re_trace_bochnerAdjointMul_self [Fintype n] :
    RCLike.re (bochnerAdjointMul 𝕜 A A).trace = bochnerNorm A ^ 2 := by
  rw [sq_bochnerNorm, trace, Finset.sum_comm]
  simp only [diag_apply, bochnerAdjointMul_apply, map_sum, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem bochnerAdjointMul_eq_conjTranspose_mul (A' : Matrix m n 𝕜) (B' : Matrix m k 𝕜) :
    bochnerAdjointMul 𝕜 A' B' = A'ᴴ * B' := by
  ext j l; simp only [bochnerAdjointMul_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.inner_apply, RCLike.star_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem isBochnerOrthonormalCols_def [DecidableEq n] (Q : Matrix m n H) :
    Q.IsBochnerOrthonormalCols 𝕜 ↔ bochnerAdjointMul 𝕜 Q Q = 1 := Iff.rfl

@[simp, grind =] theorem isBochnerOrthonormalCols_iff [DecidableEq n] {Q : Matrix m n H} :
    Q.IsBochnerOrthonormalCols 𝕜 ↔ bochnerAdjointMul 𝕜 Q Q = 1 := Iff.rfl

private lemma IsBochnerOrthonormalCols.bochnerAdjointMul_bochnerRightMul_self [Fintype n]
    [DecidableEq n] {Q : Matrix m n H} (hQ : Q.IsBochnerOrthonormalCols 𝕜) (C : Matrix n k 𝕜) :
    bochnerAdjointMul 𝕜 Q (bochnerRightMul Q C) = C := by
  rw [bochnerAdjointMul_bochnerRightMul, hQ, Matrix.one_mul]

theorem IsBochnerOrthonormalCols.bochnerRightMul_injective [Fintype n] [DecidableEq n]
    {Q : Matrix m n H} (hQ : Q.IsBochnerOrthonormalCols 𝕜) :
    Function.Injective (fun C : Matrix n k 𝕜 ↦ bochnerRightMul Q C) := fun _ _ h ↦ by
  simpa only [hQ.bochnerAdjointMul_bochnerRightMul_self] using congrArg (bochnerAdjointMul 𝕜 Q) h

open scoped Matrix.Norms.Frobenius in
/-- Isometric Frobenius preservation: `bochnerNorm (bochnerRightMul Q C) = ‖C‖`. -/
theorem IsBochnerOrthonormalCols.bochnerNorm_bochnerRightMul [Fintype n] [Fintype k] [DecidableEq n]
    {Q : Matrix m n H} (hQ : Q.IsBochnerOrthonormalCols 𝕜) (C : Matrix n k 𝕜) :
    bochnerNorm (bochnerRightMul Q C) = ‖C‖ := by
  rw [← bochnerNorm_eq_frobenius_norm C]
  refine (sq_eq_sq₀ (bochnerNorm_nonneg _) (bochnerNorm_nonneg _)).mp ?_
  rw [← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜), ← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜),
    bochnerAdjointMul_bochnerRightMul_left, bochnerAdjointMul_bochnerRightMul, hQ, Matrix.one_mul,
    bochnerAdjointMul_eq_conjTranspose_mul]

theorem bochnerNorm_bochnerLeftMul_of_conjTranspose_mul_self [Fintype p] [Fintype n]
    [DecidableEq m] {V : Matrix p m 𝕜} (hV : Vᴴ * V = 1) :
    bochnerNorm (bochnerLeftMul V A) = bochnerNorm A := by
  refine (sq_eq_sq₀ (bochnerNorm_nonneg _) (bochnerNorm_nonneg _)).mp ?_
  rw [← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜), ← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜),
    bochnerAdjointMul_bochnerLeftMul, ← bochnerLeftMul_mul, hV, one_bochnerLeftMul]

/-- **Pythagorean residual identity** for orthogonal column projection onto `Q`. -/
theorem sq_bochnerNorm_sub_bochnerRightMul_proj [Fintype n] [Fintype k] [DecidableEq n]
    {Q : Matrix m n H} (hQ : Q.IsBochnerOrthonormalCols 𝕜) (X : Matrix m k H) (C : Matrix n k 𝕜) :
    bochnerNorm (X - bochnerRightMul Q C) ^ 2 =
      bochnerNorm (X - bochnerRightMul Q (bochnerAdjointMul 𝕜 Q X)) ^ 2 +
        bochnerNorm (bochnerRightMul Q (bochnerAdjointMul 𝕜 Q X - C)) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let R := X - bochnerRightMul Q (bochnerAdjointMul 𝕜 Q X)
  let Y := bochnerRightMul Q (bochnerAdjointMul 𝕜 Q X - C)
  have hYR : bochnerAdjointMul 𝕜 Y R = 0 := by
    rw [bochnerAdjointMul_bochnerRightMul_left, bochnerAdjointMul_sub_right,
      hQ.bochnerAdjointMul_bochnerRightMul_self, sub_self, Matrix.mul_zero]
  have horth : ⟪R, Y⟫_𝕜 = 0 := inner_eq_zero_symm.mp <| by
    rw [frobenius_inner_def, Finset.sum_comm]; change ∑ l : k, bochnerAdjointMul 𝕜 Y R l l = 0
    rw [hYR]; simp
  rw [show X - bochnerRightMul Q C = R + Y by simp only [R, Y, bochnerRightMul_sub]; abel,
    bochnerNorm_eq_frobenius_norm, bochnerNorm_eq_frobenius_norm R, bochnerNorm_eq_frobenius_norm Y,
    norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

end Adjoint

end NormAndAdjoint

/-! ### 3. Column-rank, row-rank, thin SVD, and canonical Moore–Penrose pseudoinverse -/

section Ranks

/-- The `𝕜`-linear column span `Submodule.span 𝕜 (Set.range A.col)` of `A : Matrix m n H`. -/
@[expose] def bochnerColSpan (𝕜 : Type*) {H m n : Type*} [Semiring 𝕜] [AddCommMonoid H]
    [Module 𝕜 H] (A : Matrix m n H) : Submodule 𝕜 (m → H) :=
  Submodule.span 𝕜 (Set.range A.col)

/-- The *column-rank* `Module.finrank 𝕜 (bochnerColSpan 𝕜 A)` of `A : Matrix m n H`. -/
@[expose] noncomputable def bochnerColRank (𝕜 : Type*) {H m n : Type*} [Semiring 𝕜]
    [AddCommMonoid H] [Module 𝕜 H] (A : Matrix m n H) : ℕ :=
  Module.finrank 𝕜 (bochnerColSpan 𝕜 A)

/-- The *row-rank* `bochnerColRank 𝕜 Aᵀ` of `A : Matrix m n H`. -/
@[expose] noncomputable def bochnerRowRank (𝕜 : Type*) {H m n : Type*} [Semiring 𝕜]
    [AddCommMonoid H] [Module 𝕜 H] (A : Matrix m n H) : ℕ :=
  bochnerColRank 𝕜 Aᵀ

section SemiringRanks

variable {𝕜 H m n : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H] (A : Matrix m n H)

theorem bochnerColSpan_def : bochnerColSpan 𝕜 A = Submodule.span 𝕜 (Set.range A.col) := rfl

private lemma mem_bochnerColSpan_col (j : n) : A.col j ∈ bochnerColSpan 𝕜 A :=
  Submodule.subset_span ⟨j, rfl⟩

theorem bochnerColRank_def : bochnerColRank 𝕜 A = Module.finrank 𝕜 (bochnerColSpan 𝕜 A) := rfl

theorem bochnerRowRank_def : bochnerRowRank 𝕜 A = bochnerColRank 𝕜 Aᵀ := rfl

theorem bochnerColRank_transpose : bochnerColRank 𝕜 Aᵀ = bochnerRowRank 𝕜 A := rfl

@[simp, grind =] theorem bochnerRowRank_transpose : bochnerRowRank 𝕜 Aᵀ = bochnerColRank 𝕜 A := rfl

end SemiringRanks

section DivisionRing

variable {𝕜 H m n m' n' : Type*} [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H] (A : Matrix m n H)

/-- Whenever `n` is finite, `bochnerColSpan 𝕜 A` is finite-dimensional over `𝕜`. -/
instance finiteDimensional_bochnerColSpan [Finite n] : FiniteDimensional 𝕜 (bochnerColSpan 𝕜 A) :=
  FiniteDimensional.span_of_finite 𝕜 (Set.finite_range A.col)

@[simp, grind =] theorem bochnerColRank_zero : bochnerColRank 𝕜 (0 : Matrix m n H) = 0 := by
  rw [bochnerColRank_def, show bochnerColSpan 𝕜 (0 : Matrix m n H) = ⊥ from
    Submodule.span_eq_bot.mpr fun _ ⟨_, hj⟩ ↦ hj ▸ rfl, finrank_bot]

@[simp, grind =] theorem bochnerRowRank_zero : bochnerRowRank 𝕜 (0 : Matrix m n H) = 0 := by
  rw [bochnerRowRank_def, transpose_zero, bochnerColRank_zero]

@[simp, grind =] theorem bochnerColRank_eq_zero_iff [Finite n] {A : Matrix m n H} :
    bochnerColRank 𝕜 A = 0 ↔ A = 0 := by
  rw [bochnerColRank_def, Submodule.finrank_eq_zero, bochnerColSpan_def, Submodule.span_eq_bot]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (h (A.col j) ⟨j, rfl⟩) i,
    fun h ↦ by subst h; rintro _ ⟨_, rfl⟩; rfl⟩

theorem bochnerColRank_le_card [Fintype n] : bochnerColRank 𝕜 A ≤ Fintype.card n :=
  finrank_range_le_card A.col

theorem bochnerRowRank_le_card [Fintype m] : bochnerRowRank 𝕜 A ≤ Fintype.card m :=
  bochnerColRank_le_card Aᵀ

theorem bochnerColRank_submatrix_equiv (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    bochnerColRank 𝕜 (A.submatrix e₁ e₂) = bochnerColRank 𝕜 A := by
  let L : (m → H) ≃ₗ[𝕜] (m' → H) :=
    { toFun := fun v i ↦ v (e₁ i), invFun := fun w i ↦ w (e₁.symm i),
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan : bochnerColSpan 𝕜 (A.submatrix e₁ e₂) = (bochnerColSpan 𝕜 A).map L.toLinearMap := by
    rw [bochnerColSpan_def, bochnerColSpan_def,
      show (A.submatrix e₁ e₂).col = L ∘ A.col ∘ e₂ from rfl, Set.range_comp L,
      e₂.surjective.range_comp, Submodule.map_span]; rfl
  rw [bochnerColRank_def, bochnerColRank_def, hspan]; exact L.finrank_map_eq (bochnerColSpan 𝕜 A)

theorem bochnerRowRank_submatrix_equiv (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    bochnerRowRank 𝕜 (A.submatrix e₁ e₂) = bochnerRowRank 𝕜 A :=
  bochnerColRank_submatrix_equiv Aᵀ e₂ e₁

end DivisionRing

section FieldBridges

variable {𝕜 m n : Type*} [Field 𝕜] (A : Matrix m n 𝕜)

theorem bochnerColRank_eq_rank [Fintype n] : bochnerColRank 𝕜 A = A.rank :=
  A.rank_eq_finrank_span_cols.symm

theorem bochnerRowRank_eq_rank [Finite m] [Fintype n] : bochnerRowRank 𝕜 A = A.rank := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [bochnerRowRank_def, bochnerColRank_eq_rank, rank_transpose]

end FieldBridges
section OrthonormalRank

variable {𝕜 H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype m]
  [DecidableEq n]

theorem IsBochnerOrthonormalCols.bochnerColRank_eq_card [Fintype n] {Q : Matrix m n H}
    (hQ : Q.IsBochnerOrthonormalCols 𝕜) : bochnerColRank 𝕜 Q = Fintype.card n := by
  have hg : Matrix.gram 𝕜 (fun j : n ↦ WithLp.toLp 2 (Q.col j)) = 1 := hQ
  have hli := (gram_eq_one_iff_orthonormal.mp hg).linearIndependent.map'
    (WithLp.linearEquiv 2 𝕜 (m → H)).toLinearMap (LinearEquiv.ker _)
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm

end OrthonormalRank

end Ranks

section ThinSVDHelpers

private lemma conjTranspose_diagonal_ofReal {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] (f : ι → ℝ) :
    (diagonal fun s ↦ (f s : 𝕜))ᴴ = diagonal fun s ↦ (f s : 𝕜) := by
  rw [diagonal_conjTranspose]; congr 1; ext s; exact RCLike.conj_ofReal (f s)

private lemma diagonal_ofReal_mul_inv {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : ∀ s, 0 < f s) :
    diagonal (fun s ↦ (f s : 𝕜)) * diagonal (fun s ↦ ((f s)⁻¹ : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal]; ext a b; rcases eq_or_ne a b with rfl | hab
  · simp [mul_inv_cancel₀ (show (f a : 𝕜) ≠ 0 by exact_mod_cast (hf a).ne')]
  · simp [hab]

private lemma diagonal_inv_mul_ofReal {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : ∀ s, 0 < f s) :
    diagonal (fun s ↦ ((f s)⁻¹ : 𝕜)) * diagonal (fun s ↦ (f s : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal]; convert ← diagonal_ofReal_mul_inv (𝕜 := 𝕜) hf using 1
  rw [diagonal_mul_diagonal]; congr 1; ext s; exact mul_comm _ _

private lemma sq_norm_toEuclideanLin_eq_re_inner {𝕜 k' n : Type*} [RCLike 𝕜] [Fintype k']
    [Fintype n] [DecidableEq n] (N : Matrix k' n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖N.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, (Nᴴ * N).toEuclideanLin x⟫_𝕜 := by
  classical rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, toEuclideanLin,
    ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma mul_diag_cancel_conjTranspose {𝕜 m r₁ r₂ : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {U₀ : Matrix m r₂ 𝕜} {V₀ : Matrix r₁ r₂ 𝕜}
    {D Di : Matrix r₂ r₂ 𝕜} (hV₀ : V₀ᴴ * V₀ = 1) (hDDi : D * Di = 1) :
    (U₀ * D * V₀ᴴ) * (V₀ * Di * U₀ᴴ) = U₀ * U₀ᴴ := by
  calc (U₀ * D * V₀ᴴ) * (V₀ * Di * U₀ᴴ)
      = (U₀ * D * (V₀ᴴ * V₀) * Di) * U₀ᴴ := by simp only [← Matrix.mul_assoc]
    _ = U₀ * U₀ᴴ := by rw [hV₀, Matrix.mul_one, Matrix.mul_assoc U₀ D Di, hDDi, Matrix.mul_one]

private lemma isMoorePenroseInverse_mul_diag_conjTranspose {𝕜 m r₁ r₂ : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {U₀ : Matrix m r₂ 𝕜}
    {V₀ : Matrix r₁ r₂ 𝕜} {f : r₂ → ℝ} (hU₀ : U₀ᴴ * U₀ = 1) (hV₀ : V₀ᴴ * V₀ = 1)
    (hf : ∀ s, 0 < f s) : IsMoorePenroseInverse (U₀ * diagonal (fun s ↦ (f s : 𝕜)) * V₀ᴴ)
      (V₀ * diagonal (fun s ↦ ((f s)⁻¹ : 𝕜)) * U₀ᴴ) := by
  have hAG := mul_diag_cancel_conjTranspose (U₀ := U₀) hV₀ (diagonal_ofReal_mul_inv hf)
  have hGA := mul_diag_cancel_conjTranspose (U₀ := V₀) hU₀ (diagonal_inv_mul_ofReal hf)
  refine ⟨by
      simp only [hAG, ← Matrix.mul_assoc]; rw [Matrix.mul_assoc U₀ U₀ᴴ U₀, hU₀, Matrix.mul_one],
    by simp only [hGA, ← Matrix.mul_assoc]; rw [Matrix.mul_assoc V₀ V₀ᴴ V₀, hV₀, Matrix.mul_one],
    by rw [hAG, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose],
    by rw [hGA, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]⟩

end ThinSVDHelpers

/-- A *thin singular value decomposition* of `A : Matrix m n H` of column-rank
`r = bochnerColRank 𝕜 A`: `A = bochnerRightMul U (diagonal σ * Vᴴ)` with `U^* U = 1`, `Vᴴ * V = 1`,
and `σ₁ ≥ ⋯ ≥ σ_r > 0`. -/
structure BochnerThinSVD (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H) where
  /-- Left singular vectors assembled as `m × r` Bochner columns. -/
  U : Matrix m (Fin (bochnerColRank 𝕜 A)) H
  /-- Ordered positive singular values `σ_1 ≥ ⋯ ≥ σ_r > 0`. -/
  σ : Fin (bochnerColRank 𝕜 A) → ℝ
  /-- Right singular vectors assembled as `n × r` scalar columns. -/
  V : Matrix n (Fin (bochnerColRank 𝕜 A)) 𝕜
  /-- Orthonormality of the left singular columns `U^* U = 1`. -/
  orthonormal_U : U.IsBochnerOrthonormalCols 𝕜
  /-- Orthonormality of the right singular columns `Vᴴ * V = 1`. -/
  orthonormal_V : Vᴴ * V = 1
  /-- Strict positivity of all thin singular values. -/
  σ_pos : ∀ s, 0 < σ s
  /-- Nonincreasing ordering of thin singular values. -/
  σ_antitone : Antitone σ
  /-- Exact thin singular value factorization `A = U · (diag(σ) Vᴴ)`. -/
  eq_decomp : A = bochnerRightMul U (diagonal (fun s ↦ (σ s : 𝕜)) * Vᴴ)

/-- **Existence of the thin SVD** over an arbitrary inner product space `H`. -/
theorem nonempty_bochnerThinSVD (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H) :
    Nonempty (BochnerThinSVD 𝕜 A) := by
  classical
  -- Step 1: Identify `bochnerColSpan 𝕜 A` inside `ℓ₂(m, H)` and form the synthesis operator `T`.
  let fromL2 : PiLp 2 (fun _ : m ↦ H) ≃ₗ[𝕜] (m → H) := WithLp.linearEquiv 2 𝕜 (m → H)
  let eL2 := fromL2.symm; let W₂ := (bochnerColSpan 𝕜 A).map eL2.toLinearMap
  have : FiniteDimensional 𝕜 W₂ := Module.Finite.map _ _
  have hrW : Module.finrank 𝕜 W₂ = bochnerColRank 𝕜 A := eL2.finrank_map_eq (bochnerColSpan 𝕜 A)
  let T₀ : EuclideanSpace 𝕜 n →ₗ[𝕜] (m → H) :=
    { toFun := fun x i ↦ ∑ j : n, x j • A i j
      map_add' := fun _ _ ↦ by ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_smul, Finset.smul_sum] }
  let T : EuclideanSpace 𝕜 n →ₗ[𝕜] W₂ := (eL2.toLinearMap.comp T₀).codRestrict W₂ fun x ↦ by
    refine Submodule.mem_map_of_mem ?_; rw [show T₀ x = ∑ j : n, x j • A.col j by ext i; simp [T₀]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_bochnerColSpan_col A j)
  have hfrange : Module.finrank 𝕜 (LinearMap.range T) = bochnerColRank 𝕜 A := by
    have hrange : LinearMap.range T = ⊤ := eq_top_iff.mpr fun ⟨_, ⟨z, hz, rfl⟩⟩ _ ↦ by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hz
      refine ⟨WithLp.toLp 2 c, Subtype.ext ?_⟩
      change eL2 (T₀ (WithLp.toLp 2 c)) = eL2 (∑ j : n, c j • A.col j); congr 1; ext i; simp [T₀]
    rw [hrange, finrank_top, hrW]
  -- Step 2: Apply finite-dimensional SVD to `T` and assemble `U`, `σ`, `V`.
  obtain ⟨v, w, hv, hw, hT⟩ := T.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hmin : min (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) (Module.finrank 𝕜 W₂) =
      bochnerColRank 𝕜 A := by
    rw [finrank_euclideanSpace, hrW]; exact min_eq_right (bochnerColRank_le_card A)
  let eIdx := finCongr hmin.symm
  let U := Matrix.of fun i s ↦ fromL2 ((w (eIdx s) : W₂) : PiLp 2 (fun _ : m ↦ H)) i
  let V := Matrix.of fun j s ↦ WithLp.ofLp (v (eIdx s)) j
  refine ⟨⟨U, fun s ↦ T.singularValues s, V, ?_, ?_, ?_,
    fun _ _ hab ↦ T.singularValues_antitone hab, ?_⟩⟩
  -- Step 3: Verify column orthonormality, positivity of singular values, and reconstruction.
  · rw [isBochnerOrthonormalCols_iff]; ext s t
    simpa [U, fromL2, bochnerAdjointMul_apply, Matrix.one_apply, PiLp.inner_apply,
      eIdx.injective.eq_iff] using orthonormal_iff_ite.mp hw (eIdx s) (eIdx t)
  · ext s t; have hvst := orthonormal_iff_ite.mp hv (eIdx s) (eIdx t)
    simp only [eIdx.injective.eq_iff] at hvst
    simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← hvst]; simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · intro s; refine lt_of_le_of_ne (T.singularValues_nonneg s) (Ne.symm fun hz ↦ ?_)
    have hle := T.singularValues_eq_zero_iff_le_finrank_range.mp hz
    rw [hfrange] at hle; exact absurd hle (not_le_of_gt s.isLt)
  · ext i j
    have hj := congrArg (fun u : W₂ ↦ fromL2 (u : PiLp 2 (fun _ : m ↦ H)) i)
      (LinearMap.congr_fun hT (EuclideanSpace.single j 1))
    rw [show fromL2 ((T (EuclideanSpace.single j 1) : W₂) : PiLp 2 (fun _ : m ↦ H)) i = A i j by
      change T₀ (EuclideanSpace.single j 1) i = A i j; simp [T₀]] at hj
    rw [hj, bochnerRightMul_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mul_apply, diagonal_apply,
      conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← eIdx.sum_comp]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show ⟪v (eIdx s), EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 = star (V j s) by
      simp [V, EuclideanSpace.inner_single_right], show (eIdx s : ℕ) = s from rfl, smul_smul]; rfl

/-- Canonical thin SVD of `A : Matrix m n H`. -/
@[expose] noncomputable def canonicalBochnerThinSVD (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H) :
    BochnerThinSVD 𝕜 A :=
  Classical.choice (nonempty_bochnerThinSVD 𝕜 A)

/-- The ordered positive singular values `Fin (bochnerColRank 𝕜 A) → ℝ` of `A : Matrix m n H`. -/
@[expose] noncomputable def bochnerSingularValues (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H) :
    Fin (bochnerColRank 𝕜 A) → ℝ :=
  (canonicalBochnerThinSVD 𝕜 A).σ

/-- The canonical **Moore–Penrose pseudoinverse** linear operator `(m → H) →ₗ[𝕜] (n → 𝕜)`. -/
@[expose] noncomputable def bochnerPinv (𝕜 : Type*) {H m n : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H) :
    (m → H) →ₗ[𝕜] (n → 𝕜) :=
  (bochnerAdjointMul 𝕜 A A).pinv.mulVecLin.comp (bochnerAdjointVec 𝕜 A)

/-- Columnwise **Moore–Penrose pseudoinverse product** `bochnerPinvMul 𝕜 A B : Matrix n k 𝕜`. -/
@[expose] noncomputable def bochnerPinvMul (𝕜 : Type*) {H m n k : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] (A : Matrix m n H)
    (B : Matrix m k H) : Matrix n k 𝕜 :=
  (bochnerAdjointMul 𝕜 A A).pinv * bochnerAdjointMul 𝕜 A B

section ThinSVDAndPinv

variable {𝕜 H m n k l : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype m] [Fintype n] (A : Matrix m n H) (B : Matrix m k H)

theorem bochnerSingularValues_def : bochnerSingularValues 𝕜 A = (canonicalBochnerThinSVD 𝕜 A).σ :=
  rfl

theorem bochnerPinv_def :
    bochnerPinv 𝕜 A = (bochnerAdjointMul 𝕜 A A).pinv.mulVecLin.comp (bochnerAdjointVec 𝕜 A) := rfl

theorem bochnerPinvMul_def :
    bochnerPinvMul 𝕜 A B = (bochnerAdjointMul 𝕜 A A).pinv * bochnerAdjointMul 𝕜 A B := rfl

private lemma bochnerThinSVD_gram_eq {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) :
    bochnerAdjointMul 𝕜 A A = S.V * diagonal (fun s ↦ ((S.σ s) ^ 2 : 𝕜)) * S.Vᴴ := by
  let D := diagonal fun s ↦ (S.σ s : 𝕜)
  calc bochnerAdjointMul 𝕜 A A
      = bochnerAdjointMul 𝕜 (bochnerRightMul S.U (D * S.Vᴴ)) (bochnerRightMul S.U (D * S.Vᴴ)) :=
        congrArg₂ (bochnerAdjointMul 𝕜) S.eq_decomp S.eq_decomp
    _ = (S.V * (D * D)) * S.Vᴴ := by
        dsimp only [D]; rw [bochnerAdjointMul_bochnerRightMul_left,
          bochnerAdjointMul_bochnerRightMul, S.orthonormal_U, Matrix.one_mul, conjTranspose_mul,
          conjTranspose_conjTranspose, conjTranspose_diagonal_ofReal, ← Matrix.mul_assoc,
          Matrix.mul_assoc S.V]
    _ = S.V * diagonal (fun s ↦ ((S.σ s) ^ 2 : 𝕜)) * S.Vᴴ := by simp [D, diagonal_mul_diagonal, sq]

private lemma bochnerThinSVD_factor_gram {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) :
    (diagonal (fun t ↦ (S.σ t : 𝕜)) * S.Vᴴ)ᴴ * (diagonal (fun t ↦ (S.σ t : 𝕜)) * S.Vᴴ) =
      bochnerAdjointMul 𝕜 A A := by
  rw [bochnerThinSVD_gram_eq S, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_diagonal_ofReal, ← Matrix.mul_assoc, Matrix.mul_assoc S.V, diagonal_mul_diagonal]
  simp only [sq]

private lemma bochnerThinSVD_singularValues_factor [DecidableEq n] {A : Matrix m n H}
    (S : BochnerThinSVD 𝕜 A) (s : Fin (bochnerColRank 𝕜 A)) :
    (toEuclideanLin (diagonal (fun t ↦ (S.σ t : 𝕜)) * S.Vᴴ)).singularValues s = S.σ s := by
  let r := bochnerColRank 𝕜 A; let D : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun t ↦ (S.σ t : 𝕜)
  let M : Matrix (Fin r) n 𝕜 := D * S.Vᴴ; let L := Mᴴ.toEuclideanLin
  have hMM : M * Mᴴ = diagonal (fun t ↦ ((S.σ t ^ 2 : ℝ) : 𝕜)) := by
    calc M * Mᴴ = D * (S.Vᴴ * S.V) * D := by
          simp only [M, D, conjTranspose_mul, conjTranspose_conjTranspose,
            conjTranspose_diagonal_ofReal, ← Matrix.mul_assoc]
      _ = _ := by rw [S.orthonormal_V, Matrix.mul_one]; simp [D, diagonal_mul_diagonal, sq]
  let e := EuclideanSpace.basisFun (Fin r) 𝕜
  have heig (k : Fin r) : (LinearMap.adjoint L ∘ₗ L) (e k) = ((S.σ k ^ 2 : ℝ) : 𝕜) • e k := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose]
    change M.toEuclideanLin (Mᴴ.toEuclideanLin (e k)) = _
    rw [toEuclideanLin, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hMM]
    change toEuclideanLin (diagonal fun t : Fin r ↦ ((S.σ t ^ 2 : ℝ) : 𝕜)) (e k) = _
    rw [toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_diagonal_apply_self e _ k
  have hsq := L.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
    (fun _ b hab ↦ pow_le_pow_left₀ (S.σ_pos b).le (S.σ_antitone hab) 2) heig s
  rw [← LinearMap.singularValues_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint]
  exact (sq_eq_sq₀ (L.singularValues_nonneg s) (S.σ_pos s).le).mp hsq

private lemma singularValues_eq_of_gram_eq {k' : Type*} [Fintype k'] [DecidableEq n]
    {A : Matrix m n H} {N : Matrix k' n 𝕜} (hN : Nᴴ * N = bochnerAdjointMul 𝕜 A A)
    (s : Fin (bochnerColRank 𝕜 A)) :
    (toEuclideanLin N).singularValues s = bochnerSingularValues 𝕜 A s := by
  let S₀ := canonicalBochnerThinSVD 𝕜 A; let M₀ := diagonal (fun t ↦ (S₀.σ t : 𝕜)) * S₀.Vᴴ
  have hG : Nᴴ * N = M₀ᴴ * M₀ := hN.trans (bochnerThinSVD_factor_gram S₀).symm
  have hnorm (x : EuclideanSpace 𝕜 n) : ‖N.toEuclideanLin x‖ = ‖M₀.toEuclideanLin x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [sq_norm_toEuclideanLin_eq_re_inner N x, sq_norm_toEuclideanLin_eq_re_inner M₀ x, hG]
  rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm, bochnerThinSVD_singularValues_factor S₀ s,
    bochnerSingularValues_def]

/-- **Uniqueness of thin singular values.** Every `S : BochnerThinSVD 𝕜 A` has
`S.σ = bochnerSingularValues 𝕜 A`. -/
theorem BochnerThinSVD.σ_eq_bochnerSingularValues {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) :
    S.σ = bochnerSingularValues 𝕜 A := by
  classical
  ext s; rw [← bochnerThinSVD_singularValues_factor S s]
  exact singularValues_eq_of_gram_eq (bochnerThinSVD_factor_gram S) s

theorem sq_bochnerNorm_eq_sum_sq_bochnerSingularValues :
    bochnerNorm A ^ 2 = ∑ s : Fin (bochnerColRank 𝕜 A), (bochnerSingularValues 𝕜 A s) ^ 2 := by
  let S := canonicalBochnerThinSVD 𝕜 A
  rw [← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜) A, bochnerThinSVD_gram_eq S, trace_mul_cycle,
    S.orthonormal_V, Matrix.one_mul]; simp [trace, bochnerSingularValues_def, S]

/-- **Thin-SVD formula and decomposition independence for `bochnerPinvMul`**. -/
theorem BochnerThinSVD.bochnerPinvMul_eq {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) :
    bochnerPinvMul 𝕜 A B =
      S.V * diagonal (fun s ↦ ((S.σ s)⁻¹ : 𝕜)) * bochnerAdjointMul 𝕜 S.U B := by
  have hAB := (congrArg (fun M ↦ bochnerAdjointMul 𝕜 M B) S.eq_decomp).trans <| by
    rw [bochnerAdjointMul_bochnerRightMul_left, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_diagonal_ofReal]
  have hgram : (bochnerAdjointMul 𝕜 A A).pinv =
      S.V * diagonal (fun s ↦ (((S.σ s ^ 2 : ℝ))⁻¹ : 𝕜)) * S.Vᴴ := by
    have hg : bochnerAdjointMul 𝕜 A A = S.V * diagonal (fun s ↦ ((S.σ s ^ 2 : ℝ) : 𝕜)) * S.Vᴴ := by
      simpa only [RCLike.ofReal_pow] using bochnerThinSVD_gram_eq S
    exact pinv_eq_iff_isMoorePenroseInverse.mpr <| hg ▸
      isMoorePenroseInverse_mul_diag_conjTranspose S.orthonormal_V S.orthonormal_V
        fun s ↦ sq_pos_of_pos (S.σ_pos s)
  have hD : diagonal (fun s ↦ (((S.σ s ^ 2 : ℝ))⁻¹ : 𝕜)) * diagonal (fun s ↦ (S.σ s : 𝕜)) =
      diagonal (fun s ↦ ((S.σ s)⁻¹ : 𝕜)) := by
    rw [diagonal_mul_diagonal]; congr 1; ext s
    have hs : (S.σ s : 𝕜) ≠ 0 := by exact_mod_cast (S.σ_pos s).ne'
    push_cast; rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  rw [bochnerPinvMul_def, hgram, hAB]
  calc (S.V * diagonal (fun s ↦ (((S.σ s ^ 2 : ℝ))⁻¹ : 𝕜)) * S.Vᴴ) *
        (S.V * diagonal (fun s ↦ (S.σ s : 𝕜)) * bochnerAdjointMul 𝕜 S.U B)
      = (S.V * diagonal (fun s ↦ (((S.σ s ^ 2 : ℝ))⁻¹ : 𝕜)) * (S.Vᴴ * S.V) *
          diagonal (fun s ↦ (S.σ s : 𝕜))) * bochnerAdjointMul 𝕜 S.U B := by
        simp only [← Matrix.mul_assoc]
    _ = _ := by rw [S.orthonormal_V, Matrix.mul_one, Matrix.mul_assoc S.V, hD]

theorem BochnerThinSVD.bochnerPinv_apply {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) (b : m → H) :
    bochnerPinv 𝕜 A b =
      (S.V * diagonal (fun s ↦ ((S.σ s)⁻¹ : 𝕜))) *ᵥ bochnerAdjointVec 𝕜 S.U b := by
  let B' : Matrix m Unit H := Matrix.of fun i _ ↦ b i
  ext j; rw [show bochnerPinv 𝕜 A b j = bochnerPinvMul 𝕜 A B' j () by
    simp [bochnerPinv, bochnerPinvMul, B', Matrix.mul_apply, mulVec, dotProduct],
    S.bochnerPinvMul_eq B']; simp [B', Matrix.mul_apply, mulVec, dotProduct]

@[simp, grind =] theorem bochnerPinv_zero : bochnerPinv 𝕜 (0 : Matrix m n H) = 0 := by
  ext; simp [bochnerPinv]

@[simp, grind =] theorem bochnerPinvMul_zero_left :
    bochnerPinvMul 𝕜 (0 : Matrix m n H) B = 0 := by simp [bochnerPinvMul]

@[simp, grind =] theorem bochnerPinvMul_zero_right :
    bochnerPinvMul 𝕜 A (0 : Matrix m k H) = 0 := by simp [bochnerPinvMul]

theorem bochnerPinvMul_bochnerRightMul [Fintype k] (C : Matrix k l 𝕜) :
    bochnerPinvMul 𝕜 A (bochnerRightMul B C) = bochnerPinvMul 𝕜 A B * C := by
  rw [bochnerPinvMul_def, bochnerAdjointMul_bochnerRightMul, ← Matrix.mul_assoc,
    ← bochnerPinvMul_def]

private lemma bochnerThinSVD_pinvMul_self {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) :
    bochnerPinvMul 𝕜 A A = S.V * S.Vᴴ := by
  have hUA := (congrArg (bochnerAdjointMul 𝕜 S.U) S.eq_decomp).trans
    (S.orthonormal_U.bochnerAdjointMul_bochnerRightMul_self _)
  rw [S.bochnerPinvMul_eq A, hUA, ← Matrix.mul_assoc, Matrix.mul_assoc S.V,
    diagonal_inv_mul_ofReal S.σ_pos, Matrix.mul_one]

/-- First Penrose identity: `bochnerRightMul A (bochnerPinvMul 𝕜 A A) = A`. -/
@[simp, grind =] theorem bochnerRightMul_bochnerPinvMul_self :
    bochnerRightMul A (bochnerPinvMul 𝕜 A A) = A := by
  let S := canonicalBochnerThinSVD 𝕜 A; rw [bochnerThinSVD_pinvMul_self S]
  calc bochnerRightMul A (S.V * S.Vᴴ)
      = bochnerRightMul (bochnerRightMul S.U (diagonal (fun s ↦ (S.σ s : 𝕜)) * S.Vᴴ))
          (S.V * S.Vᴴ) := congrArg (fun M ↦ bochnerRightMul M (S.V * S.Vᴴ)) S.eq_decomp
    _ = bochnerRightMul S.U (diagonal (fun s ↦ (S.σ s : 𝕜)) * (S.Vᴴ * S.V) * S.Vᴴ) := by
        rw [← bochnerRightMul_mul]; congr 1; simp only [← Matrix.mul_assoc]
    _ = A := by rw [S.orthonormal_V, Matrix.mul_one, ← S.eq_decomp]

@[simp, grind =] theorem bochnerPinvMul_bochnerRightMul_bochnerPinvMul :
    bochnerPinvMul 𝕜 A (bochnerRightMul A (bochnerPinvMul 𝕜 A B)) = bochnerPinvMul 𝕜 A B := by
  rw [bochnerPinvMul_def, bochnerAdjointMul_bochnerRightMul, bochnerPinvMul_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

@[simp, grind =] theorem conjTranspose_bochnerPinvMul_self :
    (bochnerPinvMul 𝕜 A A)ᴴ = bochnerPinvMul 𝕜 A A :=
  (isHermitian_pinv_mul (bochnerAdjointMul 𝕜 A A)).eq

/-- Normal-residual orthogonality:
`bochnerAdjointMul 𝕜 A (B - bochnerRightMul A (bochnerPinvMul 𝕜 A B)) = 0`. -/
@[simp, grind =] theorem bochnerAdjointMul_sub_bochnerRightMul_bochnerPinvMul :
    bochnerAdjointMul 𝕜 A (B - bochnerRightMul A (bochnerPinvMul 𝕜 A B)) = 0 := by
  let M := bochnerAdjointMul 𝕜 A A
  have hcomm : M * M.pinv = bochnerPinvMul 𝕜 A A := (isHermitian_mul_pinv M).eq.symm.trans <| by
    rw [conjTranspose_mul, ← pinv_conjTranspose, conjTranspose_bochnerAdjointMul]; rfl
  rw [bochnerAdjointMul_sub_right, bochnerAdjointMul_bochnerRightMul, bochnerPinvMul_def,
    ← Matrix.mul_assoc, hcomm, ← conjTranspose_bochnerPinvMul_self,
    ← bochnerAdjointMul_bochnerRightMul_left, bochnerRightMul_bochnerPinvMul_self, sub_self]

@[simp, grind =] theorem rank_bochnerPinvMul_self :
    (bochnerPinvMul 𝕜 A A).rank = bochnerColRank 𝕜 A := by
  let S := canonicalBochnerThinSVD 𝕜 A; rw [bochnerThinSVD_pinvMul_self S]
  have hInner : IsInnerInverse S.V S.Vᴴ := by
    rw [isInnerInverse_iff, Matrix.mul_assoc, S.orthonormal_V, Matrix.mul_one]
  have hinj : Function.Injective S.V.mulVec := fun _ _ hxy ↦ by
    simpa only [mulVec_mulVec, S.orthonormal_V, one_mulVec] using congrArg S.Vᴴ.mulVec hxy
  rw [hInner.rank_mul_left, S.V.rank_eq_card_iff_mulVec_injective.mpr hinj, Fintype.card_fin]

theorem bochnerPinvMul_self_eq_one_of_bochnerColRank_eq_card [DecidableEq n] {A : Matrix m n H}
    (hA : bochnerColRank 𝕜 A = Fintype.card n) : bochnerPinvMul 𝕜 A A = 1 := by
  let S := canonicalBochnerThinSVD 𝕜 A; rw [bochnerThinSVD_pinvMul_self S]
  let e : n ≃ Fin (bochnerColRank 𝕜 A) := Fintype.equivFinOfCardEq hA.symm
  let W : Matrix n n 𝕜 := S.V.submatrix id e
  have hWW : Wᴴ * W = 1 := Matrix.ext fun i j ↦ by
    simpa [W, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun S.orthonormal_V (e i)) (e j)
  rw [show S.V * S.Vᴴ = W * Wᴴ from Matrix.ext fun i j ↦
    (e.sum_comp fun s ↦ S.V i s * star (S.V j s)).symm, mul_eq_one_comm.mp hWW]

theorem bochnerPinvMul_submatrix_equiv {m' n' k' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (e₃ : k' ≃ k) :
    bochnerPinvMul 𝕜 (A.submatrix e₁ e₂) (B.submatrix e₁ e₃) =
      (bochnerPinvMul 𝕜 A B).submatrix e₂ e₃ := by
  have hpinv : (bochnerAdjointMul 𝕜 (A.submatrix e₁ e₂) (A.submatrix e₁ e₂)).pinv =
      (bochnerAdjointMul 𝕜 A A).pinv.submatrix e₂ e₂ := by
    rw [bochnerAdjointMul_submatrix_equiv A A e₁ e₂ e₂, pinv_eq_iff_isMoorePenroseInverse,
      isMoorePenroseInverse_iff]
    let M := bochnerAdjointMul 𝕜 A A; have hMP := isMoorePenroseInverse_pinv M
    have h₁ := submatrix_mul_equiv M M.pinv e₂ e₂ e₂
    have h₂ := submatrix_mul_equiv M.pinv M e₂ e₂ e₂
    exact ⟨by rw [h₁, submatrix_mul_equiv, hMP.1], by rw [h₂, submatrix_mul_equiv, hMP.2.1],
      by rw [h₁, IsHermitian, conjTranspose_submatrix, hMP.2.2.1.eq],
      by rw [h₂, IsHermitian, conjTranspose_submatrix, hMP.2.2.2.eq]⟩
  rw [bochnerPinvMul_def, hpinv, bochnerAdjointMul_submatrix_equiv A B e₁ e₂ e₃,
    submatrix_mul_equiv, ← bochnerPinvMul_def]

/-- Scalar bridge: when `H = 𝕜`, `bochnerPinvMul 𝕜 A B` equals `A.pinv * B`. -/
theorem bochnerPinvMul_eq_pinv_mul (A' : Matrix m n 𝕜) (B' : Matrix m k 𝕜) :
    bochnerPinvMul 𝕜 A' B' = A'.pinv * B' := by
  let S := canonicalBochnerThinSVD 𝕜 A'
  have hU : S.Uᴴ * S.U = 1 := by
    simpa only [bochnerAdjointMul_eq_conjTranspose_mul] using
      isBochnerOrthonormalCols_iff.mp S.orthonormal_U
  have hA : A' = S.U * diagonal (fun s ↦ (S.σ s : 𝕜)) * S.Vᴴ := by
    simpa only [bochnerRightMul_eq_mul, ← Matrix.mul_assoc] using S.eq_decomp
  have hMP := isMoorePenroseInverse_mul_diag_conjTranspose hU S.orthonormal_V S.σ_pos
  rw [← hA] at hMP; rw [S.bochnerPinvMul_eq B', bochnerAdjointMul_eq_conjTranspose_mul,
    pinv_eq_iff_isMoorePenroseInverse.mpr hMP]; simp only [← Matrix.mul_assoc]

end ThinSVDAndPinv

/-! ### 4. Column basis selection, rank monotonicity, cross recovery, and Eckart–Young–Mirsky -/

section RankAndCross

private def rowRestrictLM (𝕜 H : Type*) {m p : Type*} [Semiring 𝕜] [AddCommMonoid H]
    [Module 𝕜 H] (f : p → m) : (m → H) →ₗ[𝕜] (p → H) where
  toFun v i := v (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section FieldRankBounds

variable {𝕜 H k l m n p q : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
  (C : Matrix k m 𝕜) (A : Matrix m n H) (D : Matrix n l 𝕜)

theorem bochnerColRank_bochnerLeftMul_le [Fintype m] [Finite n] :
    bochnerColRank 𝕜 (bochnerLeftMul C A) ≤ bochnerColRank 𝕜 A := by
  let L : (m → H) →ₗ[𝕜] (k → H) :=
    { toFun := fun v i ↦ ∑ s : m, C i s • v s
      map_add' := fun _ _ ↦ by ext i; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _ }
  have hspan : bochnerColSpan 𝕜 (bochnerLeftMul C A) = (bochnerColSpan 𝕜 A).map L := by
    rw [bochnerColSpan_def, bochnerColSpan_def, show (bochnerLeftMul C A).col = L ∘ A.col from rfl,
      Set.range_comp, Submodule.map_span]
  rw [bochnerColRank_def, hspan]; exact Submodule.finrank_map_le L (bochnerColSpan 𝕜 A)

private lemma bochnerColSpan_bochnerRightMul_le [Fintype n] :
    bochnerColSpan 𝕜 (bochnerRightMul A D) ≤ bochnerColSpan 𝕜 A := by
  rw [bochnerColSpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  rw [show (bochnerRightMul A D).col j = ∑ s : n, D s j • A.col s by ext; simp [Matrix.col_apply]]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (mem_bochnerColSpan_col A s)

theorem bochnerColRank_bochnerRightMul_le [Fintype n] :
    bochnerColRank 𝕜 (bochnerRightMul A D) ≤ bochnerColRank 𝕜 A :=
  Submodule.finrank_mono (bochnerColSpan_bochnerRightMul_le A D)

end FieldRankBounds

end RankAndCross

end Matrix

section

open Matrix

namespace PaperLib

/-- Right scalar-matrix multiplication `bochnerRightMul A D` has column-rank at most `D.rank`. -/
theorem Matrix.bochnerColRank_bochnerRightMul_le_rank {𝕜 H l m n : Type*} [Field 𝕜]
    [AddCommGroup H] [Module 𝕜 H] [Fintype n] [Fintype l]
    (A : Matrix m n H) (D : Matrix n l 𝕜) :
    bochnerColRank 𝕜 (bochnerRightMul A D) ≤ D.rank := by
  let SA : (n → 𝕜) →ₗ[𝕜] (m → H) :=
    { toFun := fun x i ↦ ∑ s : n, x s • A i s
      map_add' := fun _ _ ↦ by ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_smul, Finset.smul_sum] }
  have hspan : bochnerColSpan 𝕜 (bochnerRightMul A D) =
      (Submodule.span 𝕜 (Set.range D.col)).map SA := by
    rw [bochnerColSpan_def, show (bochnerRightMul A D).col = SA ∘ D.col from rfl, Set.range_comp,
      Submodule.map_span]
  rw [bochnerColRank_def, hspan, D.rank_eq_finrank_span_cols]; exact Submodule.finrank_map_le SA _

end PaperLib

end

namespace Matrix

section RankAndCross

section FieldRankBounds

variable {𝕜 H k l m n p q : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
  (C : Matrix k m 𝕜) (A : Matrix m n H) (D : Matrix n l 𝕜)

/-- Two-sided scalar-matrix multiplication cannot increase `bochnerColRank`. -/
theorem bochnerColRank_bochnerLeftMul_bochnerRightMul_le [Fintype m] [Fintype n] :
    bochnerColRank 𝕜 (bochnerRightMul (bochnerLeftMul C A) D) ≤ bochnerColRank 𝕜 A :=
  (bochnerColRank_bochnerRightMul_le (bochnerLeftMul C A) D).trans
    (bochnerColRank_bochnerLeftMul_le C A)

/-- Taking any submatrix `A.submatrix f g` cannot increase `bochnerColRank`. -/
theorem bochnerColRank_submatrix_le [Finite n] (f : p → m) (g : q → n) :
    bochnerColRank 𝕜 (A.submatrix f g) ≤ bochnerColRank 𝕜 A := by
  have hcol_le : bochnerColSpan 𝕜 (A.submatrix id g) ≤ bochnerColSpan 𝕜 A := by
    rw [bochnerColSpan_def, Submodule.span_le]; rintro _ ⟨t, rfl⟩
    exact mem_bochnerColSpan_col A (g t)
  have : FiniteDimensional 𝕜 (bochnerColSpan 𝕜 (A.submatrix id g)) :=
    Submodule.finiteDimensional_of_le hcol_le
  let Rf := rowRestrictLM 𝕜 H f
  have hspan : bochnerColSpan 𝕜 (A.submatrix f g) =
      (bochnerColSpan 𝕜 (A.submatrix id g)).map Rf := by
    rw [bochnerColSpan_def, bochnerColSpan_def,
      show (A.submatrix f g).col = Rf ∘ (A.submatrix id g).col from rfl, Set.range_comp,
      Submodule.map_span]
  calc bochnerColRank 𝕜 (A.submatrix f g)
      ≤ bochnerColRank 𝕜 (A.submatrix id g) := by
        rw [bochnerColRank_def, hspan]; exact Submodule.finrank_map_le Rf _
    _ ≤ bochnerColRank 𝕜 A := Submodule.finrank_mono hcol_le

variable (𝕜) in
/-- **Column-subset basis factorization.** Every `A : Matrix m n H` factors through `J : Finset n`
of cardinality `bochnerColRank 𝕜 A` with full-rank factors. -/
theorem exists_finset_bochnerRightMul_eq [Fintype n] :
    ∃ (J : Finset n) (B : Matrix J n 𝕜),
      J.card = bochnerColRank 𝕜 A ∧ A = bochnerRightMul (A.submatrix id (Subtype.val : J → n)) B ∧
      bochnerColRank 𝕜 (A.submatrix id (Subtype.val : J → n)) = bochnerColRank 𝕜 A ∧
      B.rank = bochnerColRank 𝕜 A := by
  classical
  -- Step 1: Extract a maximal linearly independent subset `J : Finset n` spanning `bochnerColSpan`.
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' 𝕜 A.col
  have : Finite κ := Finite.of_injective a ha; let _ : Fintype κ := Fintype.ofFinite κ
  let J : Finset n := Finset.univ.map ⟨a, ha⟩
  let eJ : κ ≃ J :=
    { toFun := fun t ↦ ⟨a t, Finset.mem_map_of_mem ⟨a, ha⟩ (Finset.mem_univ t)⟩
      invFun := fun j ↦ (Finset.mem_map.mp j.2).choose
      left_inv := fun t ↦
        ha (Finset.mem_map.mp (Finset.mem_map_of_mem ⟨a, ha⟩ (Finset.mem_univ t))).choose_spec.2
      right_inv := fun j ↦ Subtype.ext (Finset.mem_map.mp j.2).choose_spec.2 }
  have hsub : (fun j : J ↦ A.col j.1) = (A.col ∘ a) ∘ eJ.symm := by
    ext j i; have hj : (eJ (eJ.symm j)).1 = j.1 := congrArg Subtype.val (eJ.apply_symm_apply j)
    simpa [eJ] using congrArg (fun idx ↦ A i idx) hj.symm
  have hliJ : LinearIndependent 𝕜 (fun j : J ↦ A.col j.1) := hsub ▸ hli.comp _ eJ.symm.injective
  have hspanJ : bochnerColSpan 𝕜 (A.submatrix id (Subtype.val : J → n)) = bochnerColSpan 𝕜 A := by
    rw [bochnerColSpan_def, bochnerColSpan_def,
      show (A.submatrix id (Subtype.val : J → n)).col = fun j : J ↦ A.col j.1 from rfl, hsub,
      eJ.symm.surjective.range_comp, hspan]
  have hrankJ : bochnerColRank 𝕜 (A.submatrix id (Subtype.val : J → n)) = bochnerColRank 𝕜 A := by
    rw [bochnerColRank_def, bochnerColRank_def, hspanJ]
  have hcard : J.card = bochnerColRank 𝕜 A := by
    rw [← Fintype.card_coe, linearIndependent_iff_card_eq_finrank_span.mp hliJ, Set.finrank]
    exact hrankJ
  -- Step 2: Expand every column of `A` in the extracted basis to form `B` and bound `B.rank`.
  let bJ := (Module.Basis.span hliJ).map (LinearEquiv.ofEq _ _ hspanJ)
  let B : Matrix J n 𝕜 := Matrix.of fun j l ↦ bJ.repr ⟨A.col l, mem_bochnerColSpan_col A l⟩ j
  have hAB : A = bochnerRightMul (A.submatrix id (Subtype.val : J → n)) B := by
    ext i l; have hrepr := congrArg (fun v : bochnerColSpan 𝕜 A ↦ v.1 i)
      (bJ.sum_repr ⟨A.col l, mem_bochnerColSpan_col A l⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      Matrix.col_apply] at hrepr
    rw [← hrepr, bochnerRightMul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : (bJ j : m → H) i = A i j.1 := by
      dsimp only [bJ]; rw [Module.Basis.map_apply, Module.Basis.span_apply]; rfl
    rw [hbj]; rfl
  refine ⟨J, B, hcard, hAB, hrankJ, le_antisymm
    (B.rank_le_card_height.trans_eq (by rw [Fintype.card_coe, hcard])) ?_⟩
  exact (congrArg (bochnerColRank 𝕜) hAB).trans_le
    (PaperLib.Matrix.bochnerColRank_bochnerRightMul_le_rank _ B)

variable (𝕜) in
/-- `Fin`-indexed column-subset basis factorization along `J.orderEmbOfFin hcard`. -/
theorem exists_fin_colSelect_bochnerRightMul_eq {m' n' : ℕ} (A' : Matrix (Fin m') (Fin n') H) :
    ∃ (J : Finset (Fin n')) (hcard : J.card = bochnerColRank 𝕜 A')
      (B : Matrix (Fin (bochnerColRank 𝕜 A')) (Fin n') 𝕜),
      A' = bochnerRightMul (A'.submatrix id (J.orderEmbOfFin hcard)) B ∧
      bochnerColRank 𝕜 (A'.submatrix id (J.orderEmbOfFin hcard)) = bochnerColRank 𝕜 A' ∧
      B.rank = bochnerColRank 𝕜 A' := by
  obtain ⟨J, B₀, hcard, hAB₀, hrankJ, hBrank⟩ := exists_finset_bochnerRightMul_eq 𝕜 A'
  let eFin : Fin (bochnerColRank 𝕜 A') ≃ J := (J.orderIsoOfFin hcard).toEquiv
  have hemb : (J.orderEmbOfFin hcard : Fin (bochnerColRank 𝕜 A') → Fin n') =
      Subtype.val ∘ eFin := by ext; rfl
  refine ⟨J, hcard, B₀.submatrix eFin id, ?_, ?_, ?_⟩
  · rw [show A'.submatrix id (J.orderEmbOfFin hcard) =
        (A'.submatrix id (Subtype.val : J → Fin n')).submatrix id eFin by rw [hemb]; rfl,
      submatrix_bochnerRightMul_equiv (A'.submatrix id (Subtype.val : J → Fin n')) B₀ id eFin id]
    exact hAB₀
  · rw [show A'.submatrix id (J.orderEmbOfFin hcard) =
        (A'.submatrix id (Subtype.val : J → Fin n')).submatrix (Equiv.refl _) eFin by
        rw [hemb]; rfl, bochnerColRank_submatrix_equiv, hrankJ]
  · exact (bochnerColRank_eq_rank (B₀.submatrix eFin (Equiv.refl (Fin n')))).symm.trans <|
      (bochnerColRank_submatrix_equiv B₀ eFin (Equiv.refl (Fin n'))).trans <|
        (bochnerColRank_eq_rank B₀).trans hBrank

end FieldRankBounds

section CrossAndEckartYoung

variable {𝕜 H m n p q : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **One-sided pseudoinverse cross recovery equivalence.** One-sided cross interpolation recovers
`A` if and only if `bochnerColRank 𝕜 (A.submatrix I J) = bochnerColRank 𝕜 A`. -/
theorem eq_bochnerRightMul_bochnerPinvMul_submatrix_iff [Finite n] [Fintype p] [Fintype q]
    (A : Matrix m n H) (I : p → m) (J : q → n) :
    A = bochnerRightMul (A.submatrix id J)
          (bochnerPinvMul 𝕜 (A.submatrix I J) (A.submatrix I id)) ↔
      bochnerColRank 𝕜 (A.submatrix I J) = bochnerColRank 𝕜 A := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let P : Matrix q n 𝕜 := bochnerPinvMul 𝕜 (A.submatrix I J) (A.submatrix I id)
  refine ⟨fun hA ↦ le_antisymm (bochnerColRank_submatrix_le A I J) ?_, fun hrank ↦ ?_⟩
  -- Step 1 (`→`): bound `bochnerColRank 𝕜 A` by `P.rank ≤ bochnerColRank 𝕜 (A.submatrix I J)`.
  · let S₀ := canonicalBochnerThinSVD 𝕜 (A.submatrix I J)
    have hPrank : P.rank ≤ bochnerColRank 𝕜 (A.submatrix I J) := by
      rw [show P = _ from S₀.bochnerPinvMul_eq _]
      exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
    exact (congrArg (bochnerColRank 𝕜) hA).trans_le
      ((PaperLib.Matrix.bochnerColRank_bochnerRightMul_le_rank _ P).trans hPrank)
  -- Step 2 (`←`): factor `A = A(:, J) · X`, deduce residual `D` vanishes on rows `I`.
  · have hcolJ_le : bochnerColSpan 𝕜 (A.submatrix id J) ≤ bochnerColSpan 𝕜 A := by
      rw [bochnerColSpan_def, Submodule.span_le]; rintro _ ⟨t, rfl⟩
      exact mem_bochnerColSpan_col A (J t)
    have hrankJ : bochnerColRank 𝕜 (A.submatrix id J) = bochnerColRank 𝕜 A :=
      le_antisymm (Submodule.finrank_mono hcolJ_le)
        (hrank ▸ bochnerColRank_submatrix_le (A.submatrix id J) I id)
    have hspanJ := Submodule.eq_of_le_of_finrank_eq hcolJ_le hrankJ
    have hex : ∀ j : n, ∃ c : q → 𝕜, ∑ t : q, c t • (A.submatrix id J).col t = A.col j := by
      intro j; have hmem : A.col j ∈ bochnerColSpan 𝕜 (A.submatrix id J) :=
        hspanJ.symm ▸ mem_bochnerColSpan_col A j
      rw [bochnerColSpan_def] at hmem; exact (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hmem
    let X : Matrix q n 𝕜 := Matrix.of fun t j ↦ (hex j).choose t
    have hAX : A = bochnerRightMul (A.submatrix id J) X := by
      ext i j; rw [bochnerRightMul_apply]
      simpa only [X, of_apply, submatrix_apply, id_eq, Finset.sum_apply, Pi.smul_apply,
        Matrix.col_apply] using (congrFun (hex j).choose_spec i).symm
    have hP : P = bochnerPinvMul 𝕜 (A.submatrix I J) (A.submatrix I J) * X := by
      dsimp only [P]; rw [congrArg (fun M ↦ M.submatrix I id) hAX, submatrix_bochnerRightMul,
        submatrix_id_id]; exact bochnerPinvMul_bochnerRightMul _ _ _
    let D := A - bochnerRightMul (A.submatrix id J) P
    have hDX : D = bochnerRightMul (A.submatrix id J) (X - P) :=
      (congrArg (fun M ↦ M - bochnerRightMul (A.submatrix id J) P) hAX).trans
        (bochnerRightMul_sub _ _ _).symm
    have hDI : D.submatrix I id = 0 := by
      rw [hDX, submatrix_bochnerRightMul, submatrix_id_id,
        show (A.submatrix id J).submatrix I id = A.submatrix I J from rfl, bochnerRightMul_sub, hP,
        bochnerRightMul_mul, bochnerRightMul_bochnerPinvMul_self, sub_self]
    -- Step 3 (`←`): row restriction on `bochnerColSpan (A(:, J))` is injective by equal finrank.
    let RI := rowRestrictLM 𝕜 H I
    have hmap : (bochnerColSpan 𝕜 (A.submatrix id J)).map RI =
        bochnerColSpan 𝕜 (A.submatrix I J) := by
      rw [bochnerColSpan_def, bochnerColSpan_def,
        show (A.submatrix I J).col = RI ∘ (A.submatrix id J).col from rfl, Set.range_comp,
        Submodule.map_span]
    let f := (RI.domRestrict (bochnerColSpan 𝕜 (A.submatrix id J))).codRestrict
      (bochnerColSpan 𝕜 (A.submatrix I J)) fun v ↦ hmap ▸ Submodule.mem_map_of_mem v.2
    have hsurj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
      rw [← hmap] at hw; obtain ⟨v, hv, rfl⟩ := hw; exact ⟨⟨v, hv⟩, rfl⟩
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hrankJ.trans hrank.symm)).mpr hsurj
    suffices hD0 : D = 0 from sub_eq_zero.mp hD0
    ext i j; have hmemD : D.col j ∈ bochnerColSpan 𝕜 (A.submatrix id J) := by
      rw [hDX]; exact bochnerColSpan_bochnerRightMul_le _ (X - P) (mem_bochnerColSpan_col _ j)
    have hf0 : f ⟨D.col j, hmemD⟩ = 0 := Subtype.ext (funext fun k ↦ congrFun (congrFun hDI k) j)
    exact congrFun (congrArg Subtype.val (hinj (hf0.trans (map_zero f).symm))) i

/-- The rank-`r` truncated thin SVD approximant `S.trunc r : Matrix m n H`, retaining `s.1 < r`. -/
@[expose] noncomputable def BochnerThinSVD.trunc [Fintype m] [Fintype n] {A : Matrix m n H}
    (S : BochnerThinSVD 𝕜 A) (r : ℕ) : Matrix m n H :=
  bochnerRightMul S.U
    (diagonal (fun s : Fin (bochnerColRank 𝕜 A) ↦ if s.1 < r then (S.σ s : 𝕜) else 0) * S.Vᴴ)

section Trunc

variable [Fintype m] [Fintype n] {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) (r : ℕ)

theorem BochnerThinSVD.trunc_def : S.trunc r = bochnerRightMul S.U
    (diagonal (fun s : Fin (bochnerColRank 𝕜 A) ↦ if s.1 < r then (S.σ s : 𝕜) else 0) * S.Vᴴ) :=
  rfl

private lemma bochnerColRank_bochnerRightMul_of_orthonormal {k' : Type*} [Fintype k']
    [DecidableEq k'] {Q : Matrix m k' H} (hQ : Q.IsBochnerOrthonormalCols 𝕜) (C : Matrix k' n 𝕜) :
    bochnerColRank 𝕜 (bochnerRightMul Q C) = C.rank := by
  refine le_antisymm (PaperLib.Matrix.bochnerColRank_bochnerRightMul_le_rank Q C) ?_
  let S₀ := canonicalBochnerThinSVD 𝕜 (bochnerRightMul Q C)
  have hC' := (hQ.bochnerAdjointMul_bochnerRightMul_self C).symm.trans <|
    (congrArg (bochnerAdjointMul 𝕜 Q) S₀.eq_decomp).trans (bochnerAdjointMul_bochnerRightMul _ _ _)
  exact (congrArg Matrix.rank hC').trans_le <|
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

end Trunc

end CrossAndEckartYoung

end RankAndCross

end Matrix

section

open Matrix

namespace PaperLib

/-- Exact column-rank of the truncated thin SVD approximant `S.trunc r`. -/
theorem Matrix.bochnerColRank_trunc_eq_min {𝕜 H m n : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype m] [Fintype n] {A : Matrix m n H}
    (S : BochnerThinSVD 𝕜 A) (r : ℕ) :
    bochnerColRank 𝕜 (S.trunc r) = min r (bochnerColRank 𝕜 A) := by
  classical
  let d : Fin (bochnerColRank 𝕜 A) → 𝕜 := fun s ↦ if s.1 < r then (S.σ s : 𝕜) else 0
  rw [S.trunc_def, bochnerColRank_bochnerRightMul_of_orthonormal S.orthonormal_U]
  have hV : (diagonal d * S.Vᴴ).rank = (diagonal d).rank :=
    le_antisymm (rank_mul_le_left _ _) <|
      (congrArg Matrix.rank (by rw [Matrix.mul_assoc, S.orthonormal_V, Matrix.mul_one] :
        diagonal d = (diagonal d * S.Vᴴ) * S.V)).trans_le (rank_mul_le_left _ _)
  have hne (s : Fin (bochnerColRank 𝕜 A)) : d s ≠ 0 ↔ s.1 < r := by
    have hs : (S.σ s : 𝕜) ≠ 0 := by exact_mod_cast (S.σ_pos s).ne'
    by_cases h : s.1 < r <;> simp [d, h, hs]
  rw [hV, rank_diagonal, Fintype.card_subtype, Finset.filter_congr fun s _ ↦ hne s,
    Fin.card_filter_val_lt, min_comm]

end PaperLib

end

namespace Matrix

section RankAndCross

section CrossAndEckartYoung

variable {𝕜 H m n p q : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Trunc

variable [Fintype m] [Fintype n] {A : Matrix m n H} (S : BochnerThinSVD 𝕜 A) (r : ℕ)

theorem BochnerThinSVD.bochnerColRank_trunc_le : bochnerColRank 𝕜 (S.trunc r) ≤ r :=
  (PaperLib.Matrix.bochnerColRank_trunc_eq_min S r).trans_le (min_le_left _ _)

theorem BochnerThinSVD.bochnerColRank_trunc_eq_of_le {r : ℕ} (hr : r ≤ bochnerColRank 𝕜 A) :
    bochnerColRank 𝕜 (S.trunc r) = r :=
  (PaperLib.Matrix.bochnerColRank_trunc_eq_min S r).trans (min_eq_left hr)

theorem BochnerThinSVD.sq_bochnerNorm_sub_trunc : bochnerNorm (A - S.trunc r) ^ 2 =
    ∑ s ∈ Finset.univ.filter (fun s : Fin (bochnerColRank 𝕜 A) ↦ r ≤ s.1), (S.σ s) ^ 2 := by
  let dt : Fin (bochnerColRank 𝕜 A) → ℝ := fun s ↦ if r ≤ s.1 then S.σ s else 0
  have hdiff : A - S.trunc r = bochnerRightMul S.U (diagonal (fun s ↦ (dt s : 𝕜)) * S.Vᴴ) := by
    rw [congrArg (fun M ↦ M - S.trunc r) S.eq_decomp, S.trunc_def, ← bochnerRightMul_sub,
      ← Matrix.sub_mul]; congr 2; ext a b; by_cases ha : a = b
    · subst ha; by_cases hlt : a.1 < r
      · simp [dt, hlt, not_le_of_gt hlt]
      · simp [dt, hlt, not_lt.mp hlt]
    · simp [ha]
  rw [hdiff]
  open scoped Matrix.Norms.Frobenius in
  rw [S.orthonormal_U.bochnerNorm_bochnerRightMul, ← bochnerNorm_eq_frobenius_norm,
    ← re_trace_bochnerAdjointMul_self (𝕜 := 𝕜), bochnerAdjointMul_eq_conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_diagonal_ofReal,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc S.Vᴴ S.V, S.orthonormal_V,
    Matrix.one_mul, diagonal_mul_diagonal, trace]
  simp only [diag_apply, diagonal_apply, ↓reduceIte, map_sum, ← sq, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : r ≤ s.1 <;> simp [dt, hs]

/-- **Eckart–Young–Mirsky Frobenius low-rank optimality for Bochner matrices.** -/
theorem sum_sq_bochnerSingularValues_le_sq_bochnerNorm_sub_of_colRank_le (A : Matrix m n H)
    {X : Matrix m n H} {r : ℕ} (hX : bochnerColRank 𝕜 X ≤ r) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin (bochnerColRank 𝕜 A) ↦ r ≤ s.1),
      (bochnerSingularValues 𝕜 A s) ^ 2 ≤ bochnerNorm (A - X) ^ 2 := by
  classical
  open scoped Matrix.Norms.Frobenius in
  -- Step 1: Compress `A` and `X` into a joint orthonormal column frame `Q` from `[A, X]`.
  let AX : Matrix m (n ⊕ n) H := Matrix.of fun i ↦ Sum.elim (A i) (X i)
  let SX := canonicalBochnerThinSVD 𝕜 AX; let Q := SX.U; let hQ := SX.orthonormal_U
  let M_AX := diagonal (fun s ↦ (SX.σ s : 𝕜)) * SX.Vᴴ
  let A₀ := M_AX.submatrix id Sum.inl; let X₀ := M_AX.submatrix id Sum.inr
  have hA₀ : A = bochnerRightMul Q A₀ := congrArg (fun M ↦ M.submatrix id Sum.inl) SX.eq_decomp
  have hX₀ : X = bochnerRightMul Q X₀ := congrArg (fun M ↦ M.submatrix id Sum.inr) SX.eq_decomp
  have hX₀rank : X₀.rank ≤ r := by
    rwa [← bochnerColRank_bochnerRightMul_of_orthonormal hQ X₀, ← hX₀]
  have hGram : A₀ᴴ * A₀ = bochnerAdjointMul 𝕜 A A := by
    conv_rhs => rw [hA₀]; rw [bochnerAdjointMul_bochnerRightMul_left,
      bochnerAdjointMul_bochnerRightMul, hQ, Matrix.one_mul]
  have hle : bochnerColRank 𝕜 A ≤
      min (Fintype.card n) (Fintype.card (Fin (bochnerColRank 𝕜 AX))) := by
    rw [show bochnerColRank 𝕜 A = A₀.rank by
      rw [← bochnerColRank_bochnerRightMul_of_orthonormal hQ A₀, ← hA₀]]
    exact le_min A₀.rank_le_card_width A₀.rank_le_card_height
  -- Step 2: Apply the scalar Eckart–Young–Mirsky bound to `A₀` and `X₀` in the shared frame.
  rw [show bochnerNorm (A - X) ^ 2 = ‖A₀ - X₀‖ ^ 2 by
    rw [hA₀, hX₀, ← bochnerRightMul_sub, hQ.bochnerNorm_bochnerRightMul]]
  refine le_trans ?_ (sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A₀ hX₀rank)
  let g : Fin (min (Fintype.card n) (Fintype.card (Fin (bochnerColRank 𝕜 AX)))) → ℝ :=
    fun j ↦ ((toEuclideanLin A₀).singularValues (j : ℕ)) ^ 2
  calc ∑ s ∈ Finset.univ.filter (fun s : Fin (bochnerColRank 𝕜 A) ↦ r ≤ s.1),
          (bochnerSingularValues 𝕜 A s) ^ 2
      = ∑ s ∈ Finset.univ.filter (fun s : Fin (bochnerColRank 𝕜 A) ↦ r ≤ s.1),
          g (Fin.castLE hle s) := Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [g]; rw [Fin.val_castLE, singularValues_eq_of_gram_eq hGram s]
    _ = ∑ j ∈ (Finset.univ.filter (fun s : Fin (bochnerColRank 𝕜 A) ↦ r ≤ s.1)).map
          ⟨Fin.castLE hle, Fin.castLE_injective hle⟩, g j :=
        (Finset.sum_map _ ⟨Fin.castLE hle, Fin.castLE_injective hle⟩ g).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hj
        simpa using (Finset.mem_filter.mp hs).2) fun _ _ _ ↦ sq_nonneg _

end Trunc

end CrossAndEckartYoung

end RankAndCross

/-! ### 5. Concrete infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses -/

section LpWitnesses

/-- Concrete `2 × 2` Bochner matrix `[e₀, e₁; 0, 0]` over `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`). -/
@[expose] noncomputable def bochnerLpWitness : Matrix (Fin 2) (Fin 2) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Matrix.of fun (i j : Fin 2) ↦ if i = 0 then lp.single 2 (j : ℕ) (1 : ℝ) else 0

theorem bochnerLpWitness_def : bochnerLpWitness =
    Matrix.of fun (i j : Fin 2) ↦ if i = 0 then lp.single 2 (j : ℕ) (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem bochnerLpWitness_apply (i j : Fin 2) :
    bochnerLpWitness i j = if i = 0 then lp.single 2 (j : ℕ) (1 : ℝ) else 0 := rfl

theorem isBochnerOrthonormalCols_bochnerLpWitness :
    bochnerLpWitness.IsBochnerOrthonormalCols ℝ := by
  rw [isBochnerOrthonormalCols_iff]; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [bochnerAdjointMul_apply, Fin.sum_univ_two, lp.inner_single_left]

@[simp, grind =] theorem bochnerColRank_bochnerLpWitness :
    bochnerColRank ℝ bochnerLpWitness = 2 := by
  simpa using isBochnerOrthonormalCols_bochnerLpWitness.bochnerColRank_eq_card

@[simp, grind =] theorem bochnerRowRank_bochnerLpWitness :
    bochnerRowRank ℝ bochnerLpWitness = 1 := by
  rw [bochnerRowRank_def, bochnerColRank_def, bochnerColSpan_def]
  let v : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := bochnerLpWitnessᵀ.col 0
  have hv0 : v ≠ 0 := fun hv ↦ by
    have h0 : (v 0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 :=
      congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) (congrFun hv 0)
    change (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 at h0
    rw [lp.coeFn_single, Pi.single_eq_same] at h0; exact one_ne_zero h0
  have hc1 : bochnerLpWitnessᵀ.col 1 = 0 := by ext j; fin_cases j <;> simp [Matrix.col_apply]
  have hrange : Set.range bochnerLpWitnessᵀ.col = {0, v} := by
    ext w; simp only [Set.mem_range, Fin.exists_fin_two, hc1, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  rw [hrange, Submodule.span_insert_zero, finrank_span_singleton hv0]

/-- Strict separation of column-rank and row-rank over `ℓ²(ℕ, ℝ)`. -/
theorem bochnerColRank_ne_bochnerRowRank_bochnerLpWitness :
    bochnerColRank ℝ bochnerLpWitness ≠ bochnerRowRank ℝ bochnerLpWitness := by
  rw [bochnerColRank_bochnerLpWitness, bochnerRowRank_bochnerLpWitness]; decide

/-- Existential witness over `ℓ²(ℕ, ℝ)` with `bochnerColRank ℝ A = 2 ≠ 1 = bochnerRowRank ℝ A`. -/
theorem exists_bochnerColRank_ne_bochnerRowRank_lp :
    ∃ A : Matrix (Fin 2) (Fin 2) (lp (fun _ : ℕ ↦ ℝ) 2),
      bochnerColRank ℝ A = 2 ∧ bochnerRowRank ℝ A = 1 ∧
        bochnerColRank ℝ A ≠ bochnerRowRank ℝ A :=
  ⟨bochnerLpWitness, bochnerColRank_bochnerLpWitness, bochnerRowRank_bochnerLpWitness,
    bochnerColRank_ne_bochnerRowRank_bochnerLpWitness⟩

/-- Positive cross-recovery witness on `ℓ²(ℕ, ℝ)` from the `1 × 2` top-row submatrix. -/
theorem bochnerLpWitness_cross_eq :
    let I : Fin 1 → Fin 2 := fun _ ↦ 0
    bochnerLpWitness = bochnerRightMul (bochnerLpWitness.submatrix id id)
      (bochnerPinvMul ℝ (bochnerLpWitness.submatrix I id) (bochnerLpWitness.submatrix I id)) := by
  intro I; rw [eq_bochnerRightMul_bochnerPinvMul_submatrix_iff, bochnerColRank_bochnerLpWitness]
  have horth : (bochnerLpWitness.submatrix I id).IsBochnerOrthonormalCols ℝ := by
    rw [isBochnerOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;> simp [I, bochnerAdjointMul_apply, lp.inner_single_left]
  simpa using horth.bochnerColRank_eq_card

/-- Negative cross-recovery witness on `ℓ²(ℕ, ℝ)` on the rank-`1` `(0, 0)` submatrix. -/
theorem bochnerLpWitness_cross_ne :
    let I : Fin 1 → Fin 2 := fun _ ↦ 0
    bochnerColRank ℝ (bochnerLpWitness.submatrix I I) = 1 ∧
      bochnerLpWitness ≠ bochnerRightMul (bochnerLpWitness.submatrix id I)
        (bochnerPinvMul ℝ (bochnerLpWitness.submatrix I I) (bochnerLpWitness.submatrix I id)) := by
  intro I
  have horth : (bochnerLpWitness.submatrix I I).IsBochnerOrthonormalCols ℝ := by
    rw [isBochnerOrthonormalCols_iff]; ext a b
    fin_cases a; fin_cases b; simp [I, bochnerAdjointMul_apply]
  have hr : bochnerColRank ℝ (bochnerLpWitness.submatrix I I) = 1 := by
    simpa using horth.bochnerColRank_eq_card
  refine ⟨hr, ?_⟩
  rw [ne_eq, eq_bochnerRightMul_bochnerPinvMul_submatrix_iff, hr, bochnerColRank_bochnerLpWitness]
  decide

end LpWitnesses

end Matrix
