/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixQR
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Square-Root Covariance Factorization and QR-Based Kalman Filtering Steps

This module develops a rank-agnostic algebraic and QR-existence theory for matrix square roots
(`C = L * Lᵀ`) over `ℝ` and the linear-algebraic update primitives of square-root covariance
filtering: QR-based covariance extrapolation (`Φ * C * Φᵀ + SigmaMat`), QR-based conventional
measurement update (innovation factor, cross-covariance identity, Kalman gain formula, and
posterior covariance square root), and the Joseph-form covariance square-root update. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

- `Matrix.IsMatrixSqrt`: predicate `C = L * Lᵀ` expressing that `L` is a real matrix square root
  of `C`.
- `Matrix.extrapolationSqrtStack`, `Matrix.qrUpperStack`: stacked prediction pre-array
  `[(L_Cᵀ * Φᵀ); L_Sigmaᵀ]` and zero-padded upper QR output `[R; 0]`.
- `Matrix.correctionSqrtStack`, `Matrix.correctionQrUpper`: block pre-array and block
  upper-triangular post-array for conventional square-root measurement updates.
- `Matrix.josephSqrtUpdate`: Joseph-form square-root covariance update `(1 - K * H) * L`.

## Main results

- **Matrix square-root invariants**: `Matrix.isMatrixSqrt_def`, `Matrix.isMatrixSqrt_iff`,
  `Matrix.isMatrixSqrt_mul_transpose`, `Matrix.IsMatrixSqrt.isSymm`,
  `Matrix.IsMatrixSqrt.posSemidef`, `Matrix.IsMatrixSqrt.mul_orthogonal`,
  `Matrix.IsMatrixSqrt.mul_orthogonal_of_transpose_mul`, `Matrix.IsMatrixSqrt.conj`,
  `Matrix.IsMatrixSqrt.kronecker`, `Matrix.isUnit_of_isMatrixSqrt_transpose`.
- **QR-based covariance extrapolation**: `Matrix.extrapolationSqrtStack_transpose_mul_self`,
  `Matrix.IsMatrixSqrt.extrapolationSqrtStack_transpose_mul_self`,
  `Matrix.qrUpperStack_transpose_mul_self`, `Matrix.isMatrixSqrt_of_extrapolation_qr`,
  `Matrix.exists_extrapolation_qr`.
- **Conventional QR measurement update**: `Matrix.correctionSqrtStack_transpose_mul_self`,
  `Matrix.correctionQrUpper_transpose_mul_self`,
  `Matrix.conventional_correction_qr_gram_of_orthogonal`,
  `Matrix.conventional_correction_qr_blocks`, `Matrix.conventional_correction_qr_kalmanGain`,
  `Matrix.conventional_correction_qr_posteriorSqrt`, `Matrix.exists_conventional_correction_qr`.
- **Joseph-form square-root update**: `Matrix.isMatrixSqrt_josephSqrtUpdate`.
- **Concrete positive-definite witnesses**: `Matrix.exists_extrapolation_qr_witness`,
  `Matrix.exists_josephSqrtUpdate_witness`, `Matrix.exists_conventional_correction_qr_witness`.

## References

* G. J. Bierman, *Factorization Methods for Discrete Sequential Estimation*, Academic Press,
  New York, 1977, DOI `10.1016/s0076-5392(08)x6052-7`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th edition, Johns Hopkins University
  Press, Baltimore, MD, 2013, ISBN `978-1-4214-0794-4`, DOI `10.56021/9781421407944`.

## Tags

square-root Kalman filter, matrix square root, QR factorization, covariance propagation,
Joseph form
-/

public section

open scoped Matrix Kronecker ComplexOrder

namespace Matrix

/-! ### Private Algebraic and QR Pullback Helpers -/

section Helpers

private lemma transpose_mul_self_eq_of_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m n ℝ} {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) (hAB : A = Q * B) :
    Aᵀ * A = Bᵀ * B := by
  calc
    Aᵀ * A = (Q * B)ᵀ * (Q * B) := by rw [hAB]
    _ = Bᵀ * (Qᵀ * Q) * B := by
        rw [transpose_mul, Matrix.mul_assoc Bᵀ Qᵀ, ← Matrix.mul_assoc Qᵀ Q, ← Matrix.mul_assoc]
    _ = Bᵀ * B := by rw [hQ, Matrix.mul_one]

private lemma submatrix_transpose_mul_self_eq_one_of_mem_orthogonalGroup {α : Type*} {N : ℕ}
    [Fintype α] [DecidableEq α] (Q₀ : Matrix (Fin N) (Fin N) ℝ)
    (hQ₀ : Q₀ ∈ orthogonalGroup (Fin N) ℝ) (e : α ≃ Fin N) :
    (Q₀.submatrix e e)ᵀ * (Q₀.submatrix e e) = 1 := by
  have hQQ : Q₀ * Q₀ᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff (Fin N) ℝ).mp hQ₀
  have hQtQ : Q₀ᵀ * Q₀ = 1 := mul_eq_one_comm.mp hQQ
  have hQt : (Q₀.submatrix e e)ᵀ = Q₀ᵀ.submatrix e e := rfl
  rw [hQt, submatrix_mul_equiv Q₀ᵀ Q₀ e e e, hQtQ, submatrix_one_equiv]

private lemma posDef_fin_two_of_isMatrixSqrt_eq {C L : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C = L * Lᵀ) (a b c d : ℝ)
    (hmat : C = Matrix.of ![![a, b], ![c, d]]) (hdet : a * d - b * c ≠ 0) :
    C.PosDef := by
  have hpsd : C.PosSemidef := by
    rw [hC]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L
  rw [hpsd.posDef_iff_det_ne_zero, hmat, Matrix.det_fin_two]
  exact hdet

end Helpers

/-! ### Matrix Square Roots -/

section MatrixSqrt

/-- A square real matrix `L` is a *matrix square root* of `C` if `C = L * Lᵀ`. -/
@[expose] def IsMatrixSqrt {n : Type*} [Fintype n] (C L : Matrix n n ℝ) : Prop :=
  C = L * Lᵀ

/-- Unfolded definition of `Matrix.IsMatrixSqrt`. -/
theorem isMatrixSqrt_def {n : Type*} [Fintype n] (C L : Matrix n n ℝ) :
    IsMatrixSqrt C L ↔ C = L * Lᵀ :=
  Iff.rfl

/-- Equational characterization of `Matrix.IsMatrixSqrt`. -/
@[simp, grind =]
theorem isMatrixSqrt_iff {n : Type*} [Fintype n] {C L : Matrix n n ℝ} :
    IsMatrixSqrt C L ↔ C = L * Lᵀ :=
  Iff.rfl

/-- Every square real matrix `L` is a matrix square root of `L * Lᵀ`. -/
theorem isMatrixSqrt_mul_transpose {n : Type*} [Fintype n] (L : Matrix n n ℝ) :
    IsMatrixSqrt (L * Lᵀ) L :=
  rfl

/-- A matrix admitting a matrix square root is symmetric. -/
theorem IsMatrixSqrt.isSymm {n : Type*} [Fintype n] {C L : Matrix n n ℝ}
    (h : IsMatrixSqrt C L) : C.IsSymm := by
  rw [isMatrixSqrt_iff.mp h, IsSymm, transpose_mul, transpose_transpose]

/-- A matrix admitting a matrix square root is positive semidefinite. -/
theorem IsMatrixSqrt.posSemidef {n : Type*} [Fintype n] {C L : Matrix n n ℝ}
    (h : IsMatrixSqrt C L) : C.PosSemidef := by
  rw [isMatrixSqrt_iff.mp h]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L

/-- Right-multiplying a matrix square root `L` by an orthogonal matrix `Q` (`Q * Qᵀ = 1`) yields
another matrix square root of the same matrix `C`. -/
theorem IsMatrixSqrt.mul_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {C L Q : Matrix n n ℝ} (h : IsMatrixSqrt C L) (hQ : Q * Qᵀ = 1) :
    IsMatrixSqrt C (L * Q) := by
  rw [isMatrixSqrt_iff, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L Q Qᵀ,
    hQ, Matrix.mul_one, ← isMatrixSqrt_iff.mp h]

/-- Right-multiplying a matrix square root `L` by an orthogonal matrix `Q` satisfying `Qᵀ * Q = 1`
yields another matrix square root of `C`. -/
theorem IsMatrixSqrt.mul_orthogonal_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {C L Q : Matrix n n ℝ} (h : IsMatrixSqrt C L) (hQ : Qᵀ * Q = 1) :
    IsMatrixSqrt C (L * Q) :=
  h.mul_orthogonal (mul_eq_one_comm.mp hQ)

/-- Congruence by a square matrix `A` maps a matrix square root `L` of `C` to the matrix square
root `A * L` of `A * C * Aᵀ`. -/
theorem IsMatrixSqrt.conj {n : Type*} [Fintype n] {C L : Matrix n n ℝ}
    (h : IsMatrixSqrt C L) (A : Matrix n n ℝ) :
    IsMatrixSqrt (A * C * Aᵀ) (A * L) := by
  rw [isMatrixSqrt_iff, isMatrixSqrt_iff.mp h, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The Kronecker product of matrix square roots is a matrix square root of the Kronecker
product. -/
theorem IsMatrixSqrt.kronecker {m n : Type*} [Fintype m] [Fintype n]
    {C₁ L₁ : Matrix m m ℝ} {C₂ L₂ : Matrix n n ℝ}
    (h₁ : IsMatrixSqrt C₁ L₁) (h₂ : IsMatrixSqrt C₂ L₂) :
    IsMatrixSqrt (C₁ ⊗ₖ C₂) (L₁ ⊗ₖ L₂) := by
  rw [isMatrixSqrt_iff, isMatrixSqrt_iff.mp h₁, isMatrixSqrt_iff.mp h₂,
    ← kroneckerMap_transpose, mul_kronecker_mul]

/-- If `Rᵀ` is a matrix square root of an invertible matrix `S`, then `R` is invertible. -/
theorem isUnit_of_isMatrixSqrt_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {S R : Matrix n n ℝ} (hS : IsMatrixSqrt S Rᵀ) (hunit : IsUnit S) : IsUnit R := by
  rw [isUnit_iff_isUnit_det] at hunit ⊢
  have hdet : S.det = R.det * R.det := by
    rw [isMatrixSqrt_iff.mp hS, transpose_transpose, det_mul, det_transpose]
  rw [hdet] at hunit
  exact (IsUnit.mul_iff.mp hunit).1

end MatrixSqrt

/-! ### Square-Root Covariance Extrapolation -/

section Extrapolation

/-- Vertical stack `[(L_Cᵀ * Φᵀ); L_Sigmaᵀ]` of dimension `(n ⊕ n) × n` for QR-based covariance
extrapolation `Φ * C * Φᵀ + SigmaMat`. -/
@[expose] def extrapolationSqrtStack {n : Type*} [Fintype n] (Φ L_C L_Sigma : Matrix n n ℝ) :
    Matrix (n ⊕ n) n ℝ :=
  Matrix.of (Sum.elim (L_Cᵀ * Φᵀ) L_Sigmaᵀ)

/-- Unfolded definition of `Matrix.extrapolationSqrtStack`. -/
theorem extrapolationSqrtStack_def {n : Type*} [Fintype n] (Φ L_C L_Sigma : Matrix n n ℝ) :
    extrapolationSqrtStack Φ L_C L_Sigma = Matrix.of (Sum.elim (L_Cᵀ * Φᵀ) L_Sigmaᵀ) :=
  rfl

/-- Top-block entry evaluation of `Matrix.extrapolationSqrtStack`. -/
@[simp, grind =]
theorem extrapolationSqrtStack_apply_inl {n : Type*} [Fintype n]
    (Φ L_C L_Sigma : Matrix n n ℝ) (i j : n) :
    extrapolationSqrtStack Φ L_C L_Sigma (Sum.inl i) j = (L_Cᵀ * Φᵀ) i j :=
  rfl

/-- Bottom-block entry evaluation of `Matrix.extrapolationSqrtStack`. -/
@[simp, grind =]
theorem extrapolationSqrtStack_apply_inr {n : Type*} [Fintype n]
    (Φ L_C L_Sigma : Matrix n n ℝ) (i j : n) :
    extrapolationSqrtStack Φ L_C L_Sigma (Sum.inr i) j = L_Sigmaᵀ i j :=
  rfl

/-- Gram identity for `Matrix.extrapolationSqrtStack`:
`(extrapolationSqrtStack Φ L_C L_Sigma)ᵀ * extrapolationSqrtStack Φ L_C L_Sigma` equals
`Φ * (L_C * L_Cᵀ) * Φᵀ + L_Sigma * L_Sigmaᵀ`. -/
theorem extrapolationSqrtStack_transpose_mul_self {n : Type*} [Fintype n]
    (Φ L_C L_Sigma : Matrix n n ℝ) :
    (extrapolationSqrtStack Φ L_C L_Sigma)ᵀ * extrapolationSqrtStack Φ L_C L_Sigma =
      Φ * (L_C * L_Cᵀ) * Φᵀ + L_Sigma * L_Sigmaᵀ := by
  have h1 : (L_Cᵀ * Φᵀ)ᵀ * (L_Cᵀ * Φᵀ) = Φ * (L_C * L_Cᵀ) * Φᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : L_Sigmaᵀᵀ * L_Sigmaᵀ = L_Sigma * L_Sigmaᵀ := by
    rw [transpose_transpose]
  ext i j
  calc
    ((extrapolationSqrtStack Φ L_C L_Sigma)ᵀ * extrapolationSqrtStack Φ L_C L_Sigma) i j
      = (∑ k : n, (L_Cᵀ * Φᵀ) k i * (L_Cᵀ * Φᵀ) k j) +
          (∑ k : n, L_Sigmaᵀ k i * L_Sigmaᵀ k j) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
            extrapolationSqrtStack_apply_inl, extrapolationSqrtStack_apply_inr]
    _ = ((L_Cᵀ * Φᵀ)ᵀ * (L_Cᵀ * Φᵀ)) i j + (L_Sigmaᵀᵀ * L_Sigmaᵀ) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = (Φ * (L_C * L_Cᵀ) * Φᵀ + L_Sigma * L_Sigmaᵀ) i j := by
          rw [h1, h2, Matrix.add_apply]

/-- Covariance-factored Gram identity for `Matrix.extrapolationSqrtStack` given matrix square roots
`IsMatrixSqrt C L_C` and `IsMatrixSqrt SigmaMat L_Sigma`. -/
theorem IsMatrixSqrt.extrapolationSqrtStack_transpose_mul_self {n : Type*} [Fintype n]
    {Φ C L_C SigmaMat L_Sigma : Matrix n n ℝ}
    (hC : IsMatrixSqrt C L_C) (hSigma : IsMatrixSqrt SigmaMat L_Sigma) :
    (extrapolationSqrtStack Φ L_C L_Sigma)ᵀ * extrapolationSqrtStack Φ L_C L_Sigma =
      Φ * C * Φᵀ + SigmaMat := by
  rw [Matrix.extrapolationSqrtStack_transpose_mul_self, ← isMatrixSqrt_iff.mp hC,
    ← isMatrixSqrt_iff.mp hSigma]

/-- Square matrix `R` stacked vertically above a zero block `0 : Matrix m n ℝ` representing the
output of a rectangular QR factorization. -/
@[expose] def qrUpperStack {m n : Type*} (R : Matrix n n ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.of (Sum.elim R 0)

/-- Unfolded definition of `Matrix.qrUpperStack`. -/
theorem qrUpperStack_def {m n : Type*} (R : Matrix n n ℝ) :
    qrUpperStack (m := m) R = Matrix.of (Sum.elim R 0) :=
  rfl

/-- Top-block entry evaluation of `Matrix.qrUpperStack`. -/
@[simp, grind =]
theorem qrUpperStack_apply_inl {m n : Type*} (R : Matrix n n ℝ) (i j : n) :
    qrUpperStack (m := m) R (Sum.inl i) j = R i j :=
  rfl

/-- Bottom-block entry evaluation of `Matrix.qrUpperStack`. -/
@[simp, grind =]
theorem qrUpperStack_apply_inr {m n : Type*} (R : Matrix n n ℝ) (i : m) (j : n) :
    qrUpperStack (m := m) R (Sum.inr i) j = 0 :=
  rfl

/-- Gram identity `(qrUpperStack R)ᵀ * qrUpperStack R = Rᵀ * R`. -/
@[simp]
theorem qrUpperStack_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix n n ℝ) :
    (qrUpperStack (m := m) R)ᵀ * qrUpperStack (m := m) R = Rᵀ * R := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Soundness of QR-based covariance extrapolation**: if `IsMatrixSqrt C L_C`,
`IsMatrixSqrt SigmaMat L_Sigma`, and `extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack R`
for an orthogonal matrix `Q` (`Qᵀ * Q = 1`), then `Rᵀ` is a matrix square root of
`Φ * C * Φᵀ + SigmaMat`. -/
theorem isMatrixSqrt_of_extrapolation_qr {n : Type*} [Fintype n] [DecidableEq n]
    {Φ C L_C SigmaMat L_Sigma R : Matrix n n ℝ} {Q : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hC : IsMatrixSqrt C L_C) (hSigma : IsMatrixSqrt SigmaMat L_Sigma)
    (hQ : Qᵀ * Q = 1)
    (hQR : extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack (m := n) R) :
    IsMatrixSqrt (Φ * C * Φᵀ + SigmaMat) Rᵀ := by
  rw [isMatrixSqrt_iff, transpose_transpose]
  calc
    Φ * C * Φᵀ + SigmaMat
      = (extrapolationSqrtStack Φ L_C L_Sigma)ᵀ * extrapolationSqrtStack Φ L_C L_Sigma :=
          (hC.extrapolationSqrtStack_transpose_mul_self hSigma).symm
    _ = (qrUpperStack (m := n) R)ᵀ * qrUpperStack (m := n) R :=
          transpose_mul_self_eq_of_orthogonal_mul hQ hQR
    _ = Rᵀ * R := qrUpperStack_transpose_mul_self R

/-- **Rank-agnostic QR existence for covariance extrapolation**: for any real `Fin n × Fin n`
matrices `Φ`, `C`, `L_C`, `SigmaMat`, `L_Sigma` with `IsMatrixSqrt C L_C` and
`IsMatrixSqrt SigmaMat L_Sigma`, there exist an orthogonal matrix `Q` on `Fin n ⊕ Fin n` and an
upper-triangular matrix `R` with nonnegative diagonal entries such that
`extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack R` and
`IsMatrixSqrt (Φ * C * Φᵀ + SigmaMat) Rᵀ`. -/
theorem exists_extrapolation_qr {n : ℕ}
    {Φ C L_C SigmaMat L_Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsMatrixSqrt C L_C) (hSigma : IsMatrixSqrt SigmaMat L_Sigma) :
    ∃ (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧
      extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack (m := Fin n) R ∧
      IsMatrixSqrt (Φ * C * Φᵀ + SigmaMat) Rᵀ := by
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let M_rect : Matrix (Fin (n + n)) (Fin n) ℝ :=
    (extrapolationSqrtStack Φ L_C L_Sigma).submatrix e.symm id
  obtain ⟨Q₀, hQ₀, R₀, hR₀, hdiag₀, hfac⟩ :=
    exists_orthogonal_mul_isUpperTriangularRect (by omega : n ≤ n + n) M_rect
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Q₀.submatrix e e
  have hQ : Qᵀ * Q = 1 :=
    submatrix_transpose_mul_self_eq_one_of_mem_orthogonalGroup Q₀ hQ₀ e
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ R₀ (e (Sum.inl i)) j
  have hR_ut : R.IsUpperTriangular := by
    intro i j hij
    have hlt : (j : ℕ) < (e (Sum.inl i) : ℕ) := by
      simpa [e, finSumFinEquiv_apply_left] using hij
    exact hR₀.apply hlt
  have hR_diag : ∀ i : Fin n, 0 ≤ R i i := by
    intro i
    have hcast : e (Sum.inl i) = Fin.castLE (by omega) i :=
      Fin.ext (by simp [e, finSumFinEquiv_apply_left])
    simpa [R, hcast] using hdiag₀ i
  have hR_stack : R₀.submatrix e id = qrUpperStack (m := Fin n) R := by
    ext r j
    cases r with
    | inl i => rfl
    | inr i =>
      have hlt : (j : ℕ) < (e (Sum.inr i) : ℕ) := by
        simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
      simpa [qrUpperStack_apply_inr] using hR₀.apply hlt
  have hQR : extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack (m := Fin n) R := by
    rw [← hR_stack]
    dsimp [Q]
    rw [submatrix_mul_equiv Q₀ R₀ e e id, ← hfac]
    ext r j
    simp [M_rect]
  exact ⟨Q, R, hQ, hR_ut, hR_diag, hQR, isMatrixSqrt_of_extrapolation_qr hC hSigma hQ hQR⟩

end Extrapolation

/-! ### Conventional Square-Root Measurement Update -/

section MeasurementUpdate

/-- Block pre-array `fromBlocks 0 0 (Lᵀ * Hᵀ) Lᵀ` of type `Matrix (m ⊕ n) (m ⊕ n) ℝ` for the
QR-based conventional Kalman measurement update. -/
@[expose] def correctionSqrtStack {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks 0 0 (Lᵀ * Hᵀ) Lᵀ

/-- Unfolded definition of `Matrix.correctionSqrtStack`. -/
theorem correctionSqrtStack_def {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    correctionSqrtStack H L = Matrix.fromBlocks 0 0 (Lᵀ * Hᵀ) Lᵀ :=
  rfl

/-- Top-left block of `Matrix.correctionSqrtStack`. -/
@[simp, grind =]
theorem correctionSqrtStack_toBlocks₁₁ {m n : Type*} [Fintype n]
    (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    (correctionSqrtStack H L).toBlocks₁₁ = 0 :=
  rfl

/-- Top-right block of `Matrix.correctionSqrtStack`. -/
@[simp, grind =]
theorem correctionSqrtStack_toBlocks₁₂ {m n : Type*} [Fintype n]
    (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    (correctionSqrtStack H L).toBlocks₁₂ = 0 :=
  rfl

/-- Bottom-left block of `Matrix.correctionSqrtStack`. -/
@[simp, grind =]
theorem correctionSqrtStack_toBlocks₂₁ {m n : Type*} [Fintype n]
    (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    (correctionSqrtStack H L).toBlocks₂₁ = Lᵀ * Hᵀ :=
  rfl

/-- Bottom-right block of `Matrix.correctionSqrtStack`. -/
@[simp, grind =]
theorem correctionSqrtStack_toBlocks₂₂ {m n : Type*} [Fintype n]
    (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    (correctionSqrtStack H L).toBlocks₂₂ = Lᵀ :=
  rfl

/-- Gram identity for `Matrix.correctionSqrtStack`:
`(correctionSqrtStack H L)ᵀ * correctionSqrtStack H L` equals the block matrix
`fromBlocks (H * (L * Lᵀ) * Hᵀ) (H * (L * Lᵀ)) ((L * Lᵀ) * Hᵀ) (L * Lᵀ)`. -/
theorem correctionSqrtStack_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
      Matrix.fromBlocks (H * (L * Lᵀ) * Hᵀ) (H * (L * Lᵀ)) ((L * Lᵀ) * Hᵀ) (L * Lᵀ) := by
  rw [correctionSqrtStack_def, fromBlocks_transpose, transpose_zero, transpose_mul,
    transpose_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, transpose_transpose, Matrix.mul_assoc]

/-- Block upper-triangular post-array `fromBlocks R₁₁ R₁₂ 0 R₂₂` produced by QR factorization of
`Matrix.correctionSqrtStack H L`. -/
@[expose] def correctionQrUpper {m n : Type*} (R₁₁ : Matrix m m ℝ) (R₁₂ : Matrix m n ℝ)
    (R₂₂ : Matrix n n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂

/-- Unfolded definition of `Matrix.correctionQrUpper`. -/
theorem correctionQrUpper_def {m n : Type*} (R₁₁ : Matrix m m ℝ) (R₁₂ : Matrix m n ℝ)
    (R₂₂ : Matrix n n ℝ) :
    correctionQrUpper R₁₁ R₁₂ R₂₂ = Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂ :=
  rfl

/-- Gram identity for `Matrix.correctionQrUpper`:
`(correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂` equals
`fromBlocks (R₁₁ᵀ * R₁₁) (R₁₁ᵀ * R₁₂) (R₁₂ᵀ * R₁₁) (R₁₂ᵀ * R₁₂ + R₂₂ᵀ * R₂₂)`. -/
@[simp]
theorem correctionQrUpper_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (R₁₁ : Matrix m m ℝ) (R₁₂ : Matrix m n ℝ) (R₂₂ : Matrix n n ℝ) :
    (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂ =
      Matrix.fromBlocks (R₁₁ᵀ * R₁₁) (R₁₁ᵀ * R₁₂) (R₁₂ᵀ * R₁₁) (R₁₂ᵀ * R₁₂ + R₂₂ᵀ * R₂₂) := by
  rw [correctionQrUpper_def, fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- Orthogonal QR factorization `correctionSqrtStack H L = Q * correctionQrUpper R₁₁ R₁₂ R₂₂`
with `Qᵀ * Q = 1` implies equality of the corresponding Gram matrices. -/
theorem conventional_correction_qr_gram_of_orthogonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {L : Matrix n n ℝ}
    {Q : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    {R₁₁ : Matrix m m ℝ} {R₁₂ : Matrix m n ℝ} {R₂₂ : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1)
    (hQR : correctionSqrtStack H L = Q * correctionQrUpper R₁₁ R₁₂ R₂₂) :
    (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
      (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂ :=
  transpose_mul_self_eq_of_orthogonal_mul hQ hQR

/-- **Block identities of conventional square-root Kalman correction**: from `IsMatrixSqrt CPred L`
and equality of the Gram matrices of `correctionSqrtStack H L` and `correctionQrUpper R₁₁ R₁₂ R₂₂`,
one extracts `IsMatrixSqrt (H * CPred * Hᵀ) R₁₁ᵀ`, `R₁₂ᵀ * R₁₁ = CPred * Hᵀ`, and
`R₁₂ᵀ * R₁₂ + R₂₂ᵀ * R₂₂ = CPred`. -/
theorem conventional_correction_qr_blocks {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℝ} {CPred L : Matrix n n ℝ}
    {R₁₁ : Matrix m m ℝ} {R₁₂ : Matrix m n ℝ} {R₂₂ : Matrix n n ℝ}
    (hL : IsMatrixSqrt CPred L)
    (hGram : (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
      (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂) :
    IsMatrixSqrt (H * CPred * Hᵀ) R₁₁ᵀ ∧
      R₁₂ᵀ * R₁₁ = CPred * Hᵀ ∧
      R₁₂ᵀ * R₁₂ + R₂₂ᵀ * R₂₂ = CPred := by
  rw [correctionSqrtStack_transpose_mul_self, correctionQrUpper_transpose_mul_self,
    ← isMatrixSqrt_iff.mp hL, fromBlocks_inj] at hGram
  rcases hGram with ⟨h11, _, h21, h22⟩
  refine ⟨?_, h21.symm, h22.symm⟩
  rw [isMatrixSqrt_iff, transpose_transpose]
  exact h11

/-- **QR formula for the Kalman gain**: under the hypotheses of
`Matrix.conventional_correction_qr_blocks` and invertibility `IsUnit R₁₁`, the Kalman gain
`CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹` equals `R₁₂ᵀ * (R₁₁ᵀ)⁻¹`. -/
theorem conventional_correction_qr_kalmanGain {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {H : Matrix m n ℝ} {CPred L : Matrix n n ℝ}
    {R₁₁ : Matrix m m ℝ} {R₁₂ : Matrix m n ℝ} {R₂₂ : Matrix n n ℝ}
    (hL : IsMatrixSqrt CPred L)
    (hGram : (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
      (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂)
    (hR₁₁ : IsUnit R₁₁) :
    CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹ = R₁₂ᵀ * (R₁₁ᵀ)⁻¹ := by
  obtain ⟨hS, hcross, _⟩ := conventional_correction_qr_blocks hL hGram
  have hS_eq : H * CPred * Hᵀ = R₁₁ᵀ * R₁₁ := by
    simpa [isMatrixSqrt_iff, transpose_transpose] using hS
  have hdet₁₁ : IsUnit R₁₁.det := (isUnit_iff_isUnit_det R₁₁).mp hR₁₁
  have hdet₁₁t : IsUnit R₁₁ᵀ.det := isUnit_det_transpose R₁₁ hdet₁₁
  have hinvS : (R₁₁ᵀ * R₁₁)⁻¹ = R₁₁⁻¹ * (R₁₁ᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (R₁₁ᵀ * R₁₁) * (R₁₁⁻¹ * (R₁₁ᵀ)⁻¹)
        = R₁₁ᵀ * (R₁₁ * R₁₁⁻¹) * (R₁₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R₁₁ᵀ * 1 * (R₁₁ᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv R₁₁ hdet₁₁]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv R₁₁ᵀ hdet₁₁t]
  rw [hS_eq, hinvS, ← hcross, Matrix.mul_assoc, ← Matrix.mul_assoc R₁₁ R₁₁⁻¹ (R₁₁ᵀ)⁻¹,
    Matrix.mul_nonsing_inv R₁₁ hdet₁₁, Matrix.one_mul]

/-- **Posterior square-root identity for conventional Kalman correction**: under the hypotheses of
`Matrix.conventional_correction_qr_blocks` and `IsUnit R₁₁`, `R₂₂ᵀ` is a matrix square root of the
Joseph-form posterior covariance `(1 - K * H) * CPred * (1 - K * H)ᵀ` where
`K := CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹`. -/
theorem conventional_correction_qr_posteriorSqrt {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {CPred L : Matrix n n ℝ}
    {R₁₁ : Matrix m m ℝ} {R₁₂ : Matrix m n ℝ} {R₂₂ : Matrix n n ℝ}
    (hL : IsMatrixSqrt CPred L)
    (hGram : (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
      (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂)
    (hR₁₁ : IsUnit R₁₁) :
    IsMatrixSqrt
      ((1 - (CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹) * H) * CPred *
        (1 - (CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹) * H)ᵀ) R₂₂ᵀ := by
  obtain ⟨hS, hcross, hpost⟩ := conventional_correction_qr_blocks hL hGram
  have hK : CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹ = R₁₂ᵀ * (R₁₁ᵀ)⁻¹ :=
    conventional_correction_qr_kalmanGain hL hGram hR₁₁
  have hS_eq : H * CPred * Hᵀ = R₁₁ᵀ * R₁₁ := by
    simpa [isMatrixSqrt_iff, transpose_transpose] using hS
  have hcross_t : R₁₁ᵀ * R₁₂ = H * CPred := by
    have ht := congrArg Matrix.transpose hcross
    simpa [transpose_mul, transpose_transpose, hL.isSymm.eq] using ht
  have hdet₁₁ : IsUnit R₁₁.det := (isUnit_iff_isUnit_det R₁₁).mp hR₁₁
  have hdet₁₁t : IsUnit R₁₁ᵀ.det := isUnit_det_transpose R₁₁ hdet₁₁
  let K : Matrix n m ℝ := CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹
  have hKt : Kᵀ = R₁₁⁻¹ * R₁₂ := by
    dsimp [K]
    simp only [hK, transpose_mul, transpose_nonsing_inv, transpose_transpose]
  have hKHC : K * H * CPred = R₁₂ᵀ * R₁₂ := by
    calc
      K * H * CPred = K * (H * CPred) := Matrix.mul_assoc K H CPred
      _ = (R₁₂ᵀ * (R₁₁ᵀ)⁻¹) * (R₁₁ᵀ * R₁₂) := by
          dsimp [K]
          rw [hK, hcross_t]
      _ = R₁₂ᵀ * ((R₁₁ᵀ)⁻¹ * R₁₁ᵀ) * R₁₂ := by simp only [Matrix.mul_assoc]
      _ = R₁₂ᵀ * R₁₂ := by rw [Matrix.nonsing_inv_mul R₁₁ᵀ hdet₁₁t, Matrix.mul_one]
  have hCHKt : CPred * Hᵀ * Kᵀ = R₁₂ᵀ * R₁₂ := by
    calc
      CPred * Hᵀ * Kᵀ = (R₁₂ᵀ * R₁₁) * (R₁₁⁻¹ * R₁₂) := by rw [hcross, hKt]
      _ = R₁₂ᵀ * (R₁₁ * R₁₁⁻¹) * R₁₂ := by simp only [Matrix.mul_assoc]
      _ = R₁₂ᵀ * R₁₂ := by rw [Matrix.mul_nonsing_inv R₁₁ hdet₁₁, Matrix.mul_one]
  have hKSKt : K * (H * CPred * Hᵀ) * Kᵀ = R₁₂ᵀ * R₁₂ := by
    calc
      K * (H * CPred * Hᵀ) * Kᵀ
        = (R₁₂ᵀ * (R₁₁ᵀ)⁻¹) * (R₁₁ᵀ * R₁₁) * (R₁₁⁻¹ * R₁₂) := by
            rw [hKt]
            dsimp [K]
            rw [hK, hS_eq]
      _ = R₁₂ᵀ * ((R₁₁ᵀ)⁻¹ * R₁₁ᵀ) * (R₁₁ * R₁₁⁻¹) * R₁₂ := by
          simp only [Matrix.mul_assoc]
      _ = R₁₂ᵀ * R₁₂ := by
          rw [Matrix.nonsing_inv_mul R₁₁ᵀ hdet₁₁t, Matrix.mul_one,
            Matrix.mul_nonsing_inv R₁₁ hdet₁₁, Matrix.mul_one]
  have hcov : (1 - K * H) * CPred * (1 - K * H)ᵀ = R₂₂ᵀ * R₂₂ := by
    calc
      (1 - K * H) * CPred * (1 - K * H)ᵀ
        = (CPred - K * H * CPred) * (1 - Hᵀ * Kᵀ) := by
            rw [Matrix.sub_mul, Matrix.one_mul, transpose_sub, transpose_one, transpose_mul]
      _ = CPred - K * H * CPred - (CPred * Hᵀ * Kᵀ - K * (H * CPred * Hᵀ) * Kᵀ) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = CPred - R₁₂ᵀ * R₁₂ := by
            rw [hKHC, hCHKt, hKSKt, sub_self, sub_zero]
      _ = R₂₂ᵀ * R₂₂ := (eq_sub_of_add_eq' hpost).symm
  rw [isMatrixSqrt_iff, transpose_transpose]
  exact hcov

/-- **Rank-agnostic QR existence for conventional square-root Kalman correction**: for every
`H : Matrix (Fin m) (Fin n) ℝ` and `CPred L : Matrix (Fin n) (Fin n) ℝ` with `IsMatrixSqrt CPred L`,
there exist an orthogonal matrix `Q` on `Fin m ⊕ Fin n` and blocks `R₁₁`, `R₁₂`, `R₂₂` with `R₁₁`
and `R₂₂` upper triangular with nonnegative diagonals such that
`correctionSqrtStack H L = Q * Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂` and all block correction
identities hold. -/
theorem exists_conventional_correction_qr {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} {CPred L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsMatrixSqrt CPred L) :
    ∃ (Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
      (R₁₁ : Matrix (Fin m) (Fin m) ℝ)
      (R₁₂ : Matrix (Fin m) (Fin n) ℝ)
      (R₂₂ : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 ∧ R₁₁.IsUpperTriangular ∧ R₂₂.IsUpperTriangular ∧
      (∀ i, 0 ≤ R₁₁ i i) ∧ (∀ j, 0 ≤ R₂₂ j j) ∧
      correctionSqrtStack H L = Q * Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂ ∧
      IsMatrixSqrt (H * CPred * Hᵀ) R₁₁ᵀ ∧
      R₁₂ᵀ * R₁₁ = CPred * Hᵀ ∧
      R₁₂ᵀ * R₁₂ + R₂₂ᵀ * R₂₂ = CPred := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let M_sq : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    (correctionSqrtStack H L).submatrix e.symm e.symm
  obtain ⟨Q₀, hQ₀, R₀, hR₀, hdiag₀, hfac⟩ := exists_orthogonal_mul_isUpperTriangular M_sq
  let Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Q₀.submatrix e e
  have hQ : Qᵀ * Q = 1 :=
    submatrix_transpose_mul_self_eq_one_of_mem_orthogonalGroup Q₀ hQ₀ e
  let R_blk : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := R₀.submatrix e e
  let R₁₁ : Matrix (Fin m) (Fin m) ℝ := R_blk.toBlocks₁₁
  let R₁₂ : Matrix (Fin m) (Fin n) ℝ := R_blk.toBlocks₁₂
  let R₂₂ : Matrix (Fin n) (Fin n) ℝ := R_blk.toBlocks₂₂
  have hR₁₁_ut : R₁₁.IsUpperTriangular := by
    intro i j hij
    have hlt : e (Sum.inl j) < e (Sum.inl i) := by
      simp only [e, Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact hij
    exact hR₀ hlt
  have hR₂₂_ut : R₂₂.IsUpperTriangular := by
    intro i j hij
    have hlt : e (Sum.inr j) < e (Sum.inr i) := by
      simp only [e, Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd]
      exact Nat.add_lt_add_left hij m
    exact hR₀ hlt
  have hR₁₁_diag : ∀ i : Fin m, 0 ≤ R₁₁ i i := fun i ↦ hdiag₀ (e (Sum.inl i))
  have hR₂₂_diag : ∀ j : Fin n, 0 ≤ R₂₂ j j := fun j ↦ hdiag₀ (e (Sum.inr j))
  have hR₂₁ : R_blk.toBlocks₂₁ = 0 := by
    ext i j
    have hlt : e (Sum.inl j) < e (Sum.inr i) := by
      simp only [e, Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      omega
    exact hR₀ hlt
  have hR_eq : R_blk = Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂ := by
    rw [← hR₂₁]
    exact (fromBlocks_toBlocks R_blk).symm
  have hQR : correctionSqrtStack H L = Q * Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂ := by
    rw [← hR_eq]
    dsimp [Q, R_blk]
    rw [submatrix_mul_equiv Q₀ R₀ e e e, ← hfac]
    ext r c
    simp [M_sq]
  have hGram :
      (correctionSqrtStack H L)ᵀ * correctionSqrtStack H L =
        (correctionQrUpper R₁₁ R₁₂ R₂₂)ᵀ * correctionQrUpper R₁₁ R₁₂ R₂₂ :=
    conventional_correction_qr_gram_of_orthogonal hQ hQR
  obtain ⟨hS, hcross, hpost⟩ := conventional_correction_qr_blocks hL hGram
  exact ⟨Q, R₁₁, R₁₂, R₂₂, hQ, hR₁₁_ut, hR₂₂_ut, hR₁₁_diag, hR₂₂_diag, hQR, hS, hcross, hpost⟩

end MeasurementUpdate

/-! ### Joseph-Form Square-Root Covariance Update -/

section JosephForm

/-- Joseph-form square-root covariance update `(1 - K * H) * L`. -/
@[expose] def josephSqrtUpdate {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : Matrix n m ℝ) (H : Matrix m n ℝ) (L : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - K * H) * L

/-- Unfolded definition of `Matrix.josephSqrtUpdate`. -/
theorem josephSqrtUpdate_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : Matrix n m ℝ) (H : Matrix m n ℝ) (L : Matrix n n ℝ) :
    josephSqrtUpdate K H L = (1 - K * H) * L :=
  rfl

/-- **Joseph-form square-root update theorem**: if `L` is a matrix square root of `C`, then
`josephSqrtUpdate K H L` is a matrix square root of `(1 - K * H) * C * (1 - K * H)ᵀ`. -/
theorem isMatrixSqrt_josephSqrtUpdate {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {C L : Matrix n n ℝ} (hL : IsMatrixSqrt C L) (K : Matrix n m ℝ) (H : Matrix m n ℝ) :
    IsMatrixSqrt ((1 - K * H) * C * (1 - K * H)ᵀ) (josephSqrtUpdate K H L) := by
  rw [josephSqrtUpdate_def]
  exact hL.conj (1 - K * H)

end JosephForm

/-! ### Concrete Non-Degenerate Positive Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-degenerate positive-definite witness for QR-based covariance
extrapolation with non-diagonal transition `Φ` and strictly positive diagonal entries in `R`. -/
theorem exists_extrapolation_qr_witness :
    ∃ (Φ C L_C SigmaMat L_Sigma : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (R : Matrix (Fin 2) (Fin 2) ℝ),
      C.PosDef ∧ SigmaMat.PosDef ∧
      IsMatrixSqrt C L_C ∧ IsMatrixSqrt SigmaMat L_Sigma ∧
      Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack (m := Fin 2) R ∧
      IsMatrixSqrt (Φ * C * Φᵀ + SigmaMat) Rᵀ ∧ (Φ * C * Φᵀ + SigmaMat).PosDef := by
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let L_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 2]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := L_C * L_Cᵀ
  let L_Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 0]]
  let SigmaMat : Matrix (Fin 2) (Fin 2) ℝ := L_Sigma * L_Sigmaᵀ
  let q₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
  let q₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2]
  let q₃ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, -1 / 2] ![1 / 2, -1 / 2]
  let q₄ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![-1 / 2, -1 / 2]
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i j ↦
      Sum.elim (fun j₀ ↦ if j₀ = 0 then q₁ i else q₂ i)
        (fun j₁ ↦ if j₁ = 0 then q₃ i else q₄ i) j
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 2], ![0, 2]]
  have hC_sqrt : IsMatrixSqrt C L_C := isMatrixSqrt_mul_transpose L_C
  have hSigma_sqrt : IsMatrixSqrt SigmaMat L_Sigma := isMatrixSqrt_mul_transpose L_Sigma
  have hC_pd : C.PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq rfl 2 (-2) (-2) 4 ?_ (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      norm_num [L_C]
  have hSigma_pd : SigmaMat.PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq rfl 2 2 2 4 ?_ (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [SigmaMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      norm_num [L_Sigma]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Q, q₁, q₂, q₃, q₄, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Function.swap] <;>
      norm_num
  have hR_ut : R.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_pos : ∀ i, 0 < R i i := by
    intro i
    fin_cases i <;> norm_num [R]
  have hQR : extrapolationSqrtStack Φ L_C L_Sigma = Q * qrUpperStack (m := Fin 2) R := by
    ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [Φ, L_C, L_Sigma, Q, R, q₁, q₂, q₃, q₄, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two] <;>
      norm_num
  have hpost_sqrt : IsMatrixSqrt (Φ * C * Φᵀ + SigmaMat) Rᵀ :=
    isMatrixSqrt_of_extrapolation_qr hC_sqrt hSigma_sqrt hQ hQR
  have hpost_pd : (Φ * C * Φᵀ + SigmaMat).PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq (isMatrixSqrt_iff.mp hpost_sqrt) 4 4 4 8 ?_
      (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, SigmaMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two] <;>
      norm_num [Φ, L_C, L_Sigma]
  exact ⟨Φ, C, L_C, SigmaMat, L_Sigma, Q, R, hC_pd, hSigma_pd, hC_sqrt, hSigma_sqrt,
    hQ, hR_ut, hR_pos, hQR, hpost_sqrt, hpost_pd⟩

/-- Concrete `Fin 1 × Fin 2` positive-definite witness for the Joseph-form square-root covariance
update with nonzero observation and gain matrices. -/
theorem exists_josephSqrtUpdate_witness :
    ∃ (H : Matrix (Fin 1) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 1) ℝ)
      (C L : Matrix (Fin 2) (Fin 2) ℝ),
      C.PosDef ∧ IsMatrixSqrt C L ∧ K ≠ 0 ∧ H ≠ 0 ∧
      IsMatrixSqrt ((1 - K * H) * C * (1 - K * H)ᵀ) (josephSqrtUpdate K H L) ∧
      ((1 - K * H) * C * (1 - K * H)ᵀ).PosDef := by
  let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![0]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 2]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  have hL : IsMatrixSqrt C L := isMatrixSqrt_mul_transpose L
  have hC_pd : C.PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq rfl 4 2 2 5 ?_ (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      norm_num [L]
  have hK : K ≠ 0 := by
    intro h0
    have h00 : K 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [K] at h00
  have hH : H ≠ 0 := by
    intro h0
    have h00 : H 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [H] at h00
  have hJ : IsMatrixSqrt ((1 - K * H) * C * (1 - K * H)ᵀ) (josephSqrtUpdate K H L) :=
    isMatrixSqrt_josephSqrtUpdate hL K H
  have hJ_pd : ((1 - K * H) * C * (1 - K * H)ᵀ).PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq (isMatrixSqrt_iff.mp hJ) 1 1 1 5 ?_ (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one] <;>
      norm_num [H, K, L]
  exact ⟨H, K, C, L, hC_pd, hL, hK, hH, hJ, hJ_pd⟩

/-- Concrete `Fin 1 × Fin 2` positive-definite witness for conventional QR measurement update
exhibiting invertible `R₁₁`, exact Kalman-gain identity, and posterior square root `R₂₂ᵀ`. -/
theorem exists_conventional_correction_qr_witness :
    ∃ (H : Matrix (Fin 1) (Fin 2) ℝ) (CPred L : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
      (R₁₁ : Matrix (Fin 1) (Fin 1) ℝ) (R₁₂ : Matrix (Fin 1) (Fin 2) ℝ)
      (R₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      CPred.PosDef ∧ IsMatrixSqrt CPred L ∧ Qᵀ * Q = 1 ∧
      R₁₁.IsUpperTriangular ∧ R₂₂.IsUpperTriangular ∧ IsUnit R₁₁ ∧
      (∀ i, 0 < R₁₁ i i) ∧ (∀ j, 0 ≤ R₂₂ j j) ∧
      correctionSqrtStack H L = Q * correctionQrUpper R₁₁ R₁₂ R₂₂ ∧
      CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹ = R₁₂ᵀ * (R₁₁ᵀ)⁻¹ ∧
      IsMatrixSqrt
        ((1 - (CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹) * H) * CPred *
          (1 - (CPred * Hᵀ * (H * CPred * Hᵀ)⁻¹) * H)ᵀ) R₂₂ᵀ := by
  let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 2]]
  let CPred : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  let Q : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl _, Sum.inr 0 => 1
      | Sum.inr 0, Sum.inl _ => 1
      | Sum.inr 1, Sum.inr 1 => 1
      | _, _ => 0
  let R₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let R₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 1]]
  let R₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 2]]
  have hL : IsMatrixSqrt CPred L := isMatrixSqrt_mul_transpose L
  have hC_pd : CPred.PosDef := by
    refine posDef_fin_two_of_isMatrixSqrt_eq rfl 4 2 2 5 ?_ (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [CPred, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      norm_num [L]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Function.swap]
  have hR₁₁_ut : R₁₁.IsUpperTriangular := by
    intro i j hij
    fin_cases i; fin_cases j; simp at hij
  have hR₂₂_ut : R₂₂.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R₂₂]
  have hR₁₁_unit : IsUnit R₁₁ := by
    rw [isUnit_iff_isUnit_det, Matrix.det_fin_one]
    norm_num [R₁₁]
  have hR₁₁_pos : ∀ i, 0 < R₁₁ i i := by
    intro i
    fin_cases i
    norm_num [R₁₁]
  have hR₂₂_nonneg : ∀ j, 0 ≤ R₂₂ j j := by
    intro j
    fin_cases j <;> norm_num [R₂₂]
  have hQR : correctionSqrtStack H L = Q * correctionQrUpper R₁₁ R₁₂ R₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [correctionSqrtStack, correctionQrUpper, H, L, Q, R₁₁, R₁₂, R₂₂,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hGram := conventional_correction_qr_gram_of_orthogonal hQ hQR
  exact ⟨H, CPred, L, Q, R₁₁, R₁₂, R₂₂, hC_pd, hL, hQ, hR₁₁_ut, hR₂₂_ut, hR₁₁_unit,
    hR₁₁_pos, hR₂₂_nonneg, hQR,
    conventional_correction_qr_kalmanGain hL hGram hR₁₁_unit,
    conventional_correction_qr_posteriorSqrt hL hGram hR₁₁_unit⟩

end Witnesses

end Matrix
