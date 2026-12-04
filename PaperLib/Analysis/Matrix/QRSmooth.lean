module

public import PaperLib.Analysis.Matrix.SmoothCholesky
public import PaperLib.Analysis.Matrix.StiefelTangent
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Smooth Thin QR Factorization and Its Fréchet Derivative

This module develops the smooth thin QR retraction on the open set of real full-column-rank
matrices `Matrix.fullColRankMatrixSet n r` (building on `Matrix.smoothCholeskyUpper` from
`PaperLib.Analysis.Matrix.SmoothCholesky`), the smooth thin QR factors `Matrix.qrFactorR` and
`Matrix.qrFactorQ`, the skew extraction operator `Matrix.qrSkewOp`, the exact Fréchet derivative
`D qrFactorQ(A)[H]` (Walter–Lehmann–Lamour, Zheng, Jin–Kileel–Kolda–Ward), and a uniform
second-order Taylor remainder bound on compact subsets under the Frobenius norm.

## Main declarations

* `Matrix.qrFactorR`, `Matrix.qrFactorQ`, `Matrix.isUpperTriangular_qrFactorR`,
  `Matrix.qrFactorR_diag_pos`, `Matrix.isUnit_qrFactorR`, `Matrix.transpose_qrFactorR_mul_self`,
  `Matrix.qrFactorQ_mul_qrFactorR`, `Matrix.qrFactorQ_mem_stiefelMatrixSet`,
  `Matrix.qrFactorR_eq_of_qr`, `Matrix.qrFactorQ_eq_of_qr`,
  `Matrix.qrFactorR_of_mem_stiefelMatrixSet`, `Matrix.qrFactorQ_of_mem_stiefelMatrixSet`,
  `Matrix.orthonormalProjMat_qrFactorQ_mul_eq`, `Matrix.complProj_qrFactorQ_mul_eq_zero`,
  `Matrix.contDiffAt_qrFactorR`, `Matrix.contDiffOn_qrFactorR`, `Matrix.contDiffAt_qrFactorQ`,
  `Matrix.contDiffOn_qrFactorQ`: smooth thin QR factorization on `Matrix.fullColRankMatrixSet n r`.
* `Matrix.qrSkewOp`, `Matrix.qrFDerivCLM`, `Matrix.hasFDerivAt_qrFactorQ`,
  `Matrix.fderiv_qrFactorQ_apply`, `Matrix.fderiv_qrFactorQ_of_mem_stiefelMatrixSet`,
  `Matrix.fderiv_qrFactorQ_of_mem_stiefelTangentSubspace`: skew extraction operator and the exact
  Fréchet derivative `(1 - Q * Qᵀ) * H * R⁻¹ + Q * qrSkewOp (Qᵀ * H * R⁻¹)`.
* `Matrix.exists_qrFactorQ_taylor_bound`: uniform quadratic Taylor remainder bound for
  `Matrix.qrFactorQ` on compact subsets of `Matrix.fullColRankMatrixSet n r`.
* `Matrix.qrSkewOp_witness_fin2_fin2`, `Matrix.qrSmooth_witness_fin2_fin1`: concrete nontrivial
  witnesses.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Matrix

/-! ### 1. Smooth thin QR factors `Matrix.qrFactorR` and `Matrix.qrFactorQ` -/

section QRFactors

private noncomputable def mulCLM {l m p : ℕ} :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin p) ℝ →L[ℝ] Matrix (Fin l) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by
        ext B i j
        simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext B i j
        simp [Matrix.smul_mul] }

private lemma mulCLM_apply {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : mulCLM A B = A * B := by
  change (A * B) = A * B
  rfl

private noncomputable def transposeCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma transposeCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    transposeCLM A = Aᵀ := rfl

/-- The upper-triangular factor `R(A) = smoothCholeskyUpper (Aᵀ * A)` of the smooth thin QR
factorization of `A : Matrix (Fin n) (Fin r) ℝ`. -/
noncomputable def qrFactorR {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  smoothCholeskyUpper (Aᵀ * A)

/-- Definitional expansion of `Matrix.qrFactorR`. -/
theorem qrFactorR_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    qrFactorR A = smoothCholeskyUpper (Aᵀ * A) := rfl

/-- The orthonormal-column factor `Q(A) = A * (qrFactorR A)⁻¹` of the smooth thin QR
factorization of `A : Matrix (Fin n) (Fin r) ℝ`. -/
noncomputable def qrFactorQ {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  A * (qrFactorR A)⁻¹

/-- Definitional expansion of `Matrix.qrFactorQ`. -/
theorem qrFactorQ_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    qrFactorQ A = A * (qrFactorR A)⁻¹ := rfl

/-- For `A ∈ fullColRankMatrixSet n r`, `qrFactorR A` is upper triangular. -/
theorem isUpperTriangular_qrFactorR {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : (qrFactorR A).IsUpperTriangular :=
  isUpperTriangular_smoothCholeskyUpper hA

/-- For `A ∈ fullColRankMatrixSet n r`, every diagonal entry of `qrFactorR A` is strictly
positive. -/
theorem qrFactorR_diag_pos {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) (i : Fin r) : 0 < qrFactorR A i i :=
  smoothCholeskyUpper_diag_pos hA i

/-- For `A ∈ fullColRankMatrixSet n r`, `qrFactorR A` is invertible. -/
theorem isUnit_qrFactorR {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : IsUnit (qrFactorR A) :=
  isUnit_smoothCholeskyUpper hA

/-- For `A ∈ fullColRankMatrixSet n r`, `(qrFactorR A)ᵀ * qrFactorR A = Aᵀ * A`. -/
@[simp, grind =]
theorem transpose_qrFactorR_mul_self {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : (qrFactorR A)ᵀ * qrFactorR A = Aᵀ * A :=
  transpose_smoothCholeskyUpper_mul_self hA

/-- Thin QR reconstruction identity `qrFactorQ A * qrFactorR A = A` on
`Matrix.fullColRankMatrixSet n r`. -/
@[simp, grind =]
theorem qrFactorQ_mul_qrFactorR {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : qrFactorQ A * qrFactorR A = A := by
  have hdet : IsUnit (qrFactorR A).det := (isUnit_iff_isUnit_det _).mp (isUnit_qrFactorR hA)
  rw [qrFactorQ_def, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- For `A ∈ fullColRankMatrixSet n r`, `qrFactorQ A` lies on the real Stiefel manifold
`Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem qrFactorQ_mem_stiefelMatrixSet {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : qrFactorQ A ∈ stiefelMatrixSet (Fin n) (Fin r) := by
  have hdet : IsUnit (qrFactorR A).det := (isUnit_iff_isUnit_det _).mp (isUnit_qrFactorR hA)
  have hinv_t : (qrFactorR A)⁻¹ᵀ * (qrFactorR A)ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ hdet, transpose_one]
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, qrFactorQ_def]
  calc (A * (qrFactorR A)⁻¹)ᵀ * (A * (qrFactorR A)⁻¹)
      = (qrFactorR A)⁻¹ᵀ * (Aᵀ * A) * (qrFactorR A)⁻¹ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = (qrFactorR A)⁻¹ᵀ * ((qrFactorR A)ᵀ * qrFactorR A) * (qrFactorR A)⁻¹ := by
        rw [transpose_qrFactorR_mul_self hA]
    _ = ((qrFactorR A)⁻¹ᵀ * (qrFactorR A)ᵀ) * (qrFactorR A * (qrFactorR A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv_t, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Uniqueness of the positive-diagonal thin QR right factor: if `A = Q * R` with
`Q ∈ stiefelMatrixSet (Fin n) (Fin r)` and `R` upper triangular with positive diagonal, then
`qrFactorR A = R`. -/
theorem qrFactorR_eq_of_qr {n r : ℕ} {A Q : Matrix (Fin n) (Fin r) ℝ}
    {R : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hA : A = Q * R) :
    qrFactorR A = R := by
  have hgram : Aᵀ * A = Rᵀ * R := by
    rw [hA]
    exact (mem_stiefelMatrixSet_iff.mp hQ).transpose_mul_self_mul R
  rw [qrFactorR_def, hgram]
  exact smoothCholeskyUpper_transpose_mul_self hR hpos

/-- Uniqueness of the positive-diagonal thin QR left factor: if `A = Q * R` with
`Q ∈ stiefelMatrixSet (Fin n) (Fin r)` and `R` upper triangular with positive diagonal, then
`qrFactorQ A = Q`. -/
theorem qrFactorQ_eq_of_qr {n r : ℕ} {A Q : Matrix (Fin n) (Fin r) ℝ}
    {R : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hA : A = Q * R) :
    qrFactorQ A = Q := by
  have hdet : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  rw [qrFactorQ_def, qrFactorR_eq_of_qr hQ hR hpos hA, hA, Matrix.mul_assoc,
    mul_nonsing_inv R hdet, Matrix.mul_one]

/-- On `Matrix.stiefelMatrixSet`, `qrFactorR` equals the identity matrix. -/
theorem qrFactorR_of_mem_stiefelMatrixSet {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) : qrFactorR Q = 1 :=
  qrFactorR_eq_of_qr hQ blockTriangular_one (fun i ↦ by simp) (Matrix.mul_one Q).symm

/-- `Matrix.qrFactorQ` fixes every point of `Matrix.stiefelMatrixSet`. -/
theorem qrFactorQ_of_mem_stiefelMatrixSet {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) : qrFactorQ Q = Q :=
  qrFactorQ_eq_of_qr hQ blockTriangular_one (fun i ↦ by simp) (Matrix.mul_one Q).symm

/-- Column-space projector invariance under invertible right multiplication: for
`Q ∈ stiefelMatrixSet (Fin n) (Fin r)` and invertible `M : Matrix (Fin r) (Fin r) ℝ`,
`qrFactorQ (Q * M) * (qrFactorQ (Q * M))ᵀ = Q * Qᵀ`. -/
theorem orthonormalProjMat_qrFactorQ_mul_eq {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) {M : Matrix (Fin r) (Fin r) ℝ} (hM : IsUnit M) :
    qrFactorQ (Q * M) * (qrFactorQ (Q * M))ᵀ = Q * Qᵀ := by
  have hQM : Q * M ∈ fullColRankMatrixSet n r :=
    mul_mem_fullColRankMatrixSet_of_isUnit (stiefelMatrixSet_subset_fullColRankMatrixSet n r hQ) hM
  set R₁ := qrFactorR (Q * M)
  have hR₁_det : IsUnit R₁.det := (isUnit_iff_isUnit_det _).mp (isUnit_qrFactorR hQM)
  have hQ₁ : qrFactorQ (Q * M) = Q * (M * R₁⁻¹) := by rw [qrFactorQ_def, Matrix.mul_assoc]
  have hU_orth : (M * R₁⁻¹)ᵀ * (M * R₁⁻¹) = 1 := by
    have hinv_t : R₁⁻¹ᵀ * R₁ᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv _ hR₁_det, transpose_one]
    have hRR : R₁ᵀ * R₁ = Mᵀ * M := by
      have h1 := transpose_qrFactorR_mul_self hQM
      rwa [(mem_stiefelMatrixSet_iff.mp hQ).transpose_mul_self_mul M] at h1
    calc (M * R₁⁻¹)ᵀ * (M * R₁⁻¹)
        = R₁⁻¹ᵀ * (Mᵀ * M) * R₁⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = R₁⁻¹ᵀ * (R₁ᵀ * R₁) * R₁⁻¹ := by rw [← hRR]
      _ = (R₁⁻¹ᵀ * R₁ᵀ) * (R₁ * R₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_t, mul_nonsing_inv _ hR₁_det, Matrix.one_mul]
  have hU_t : (M * R₁⁻¹) * (M * R₁⁻¹)ᵀ = 1 := mul_eq_one_comm.mp hU_orth
  rw [hQ₁, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M * R₁⁻¹), hU_t, Matrix.one_mul]

/-- The orthogonal complement of `qrFactorQ A` annihilates `A`:
`(1 - qrFactorQ A * (qrFactorQ A)ᵀ) * A = 0` for `A ∈ fullColRankMatrixSet n r`. -/
theorem complProj_qrFactorQ_mul_eq_zero {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) :
    (1 - qrFactorQ A * (qrFactorQ A)ᵀ) * A = 0 := by
  set Q := qrFactorQ A
  have hQtQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp
    (qrFactorQ_mem_stiefelMatrixSet hA))
  conv_lhs => rhs; rw [← qrFactorQ_mul_qrFactorR hA]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Q Qᵀ, ← Matrix.mul_assoc Qᵀ Q, hQtQ,
    Matrix.one_mul, sub_self]

/-- Smoothness at a point: `Matrix.qrFactorR` is `C^∞` at every `A ∈ fullColRankMatrixSet n r`. -/
theorem contDiffAt_qrFactorR {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : ContDiffAt ℝ ⊤ (qrFactorR (n := n) (r := r)) A := by
  have hgram : ContDiff ℝ ⊤ (fun B : Matrix (Fin n) (Fin r) ℝ ↦ mulCLM (transposeCLM B) B) :=
    (mulCLM (l := r) (m := n) (p := r)).isBoundedBilinearMap.contDiff.comp
      (transposeCLM.contDiff.prodMk contDiff_id)
  have hfun : (fun B : Matrix (Fin n) (Fin r) ℝ ↦ mulCLM (transposeCLM B) B) =
      fun B : Matrix (Fin n) (Fin r) ℝ ↦ Bᵀ * B := by
    ext B i j
    rw [mulCLM_apply, transposeCLM_apply]
  rw [hfun] at hgram
  exact ContDiffAt.comp (f := fun B : Matrix (Fin n) (Fin r) ℝ ↦ Bᵀ * B) A
    (contDiffAt_smoothCholeskyUpper hA) (hgram.contDiffAt (x := A))

/-- `Matrix.qrFactorR` is `C^∞` on `Matrix.fullColRankMatrixSet n r`. -/
theorem contDiffOn_qrFactorR (n r : ℕ) :
    ContDiffOn ℝ ⊤ (qrFactorR (n := n) (r := r)) (fullColRankMatrixSet n r) :=
  fun _ hA ↦ (contDiffAt_qrFactorR hA).contDiffWithinAt

/-- Smoothness at a point: `Matrix.qrFactorQ` is `C^∞` at every `A ∈ fullColRankMatrixSet n r`. -/
theorem contDiffAt_qrFactorQ {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : ContDiffAt ℝ ⊤ (qrFactorQ (n := n) (r := r)) A := by
  have hR_cd : ContDiffAt ℝ ⊤ (qrFactorR (n := n) (r := r)) A := contDiffAt_qrFactorR hA
  have hR_inv : ContDiffAt ℝ ⊤ (fun B : Matrix (Fin n) (Fin r) ℝ ↦ (qrFactorR B)⁻¹) A := by
    have hi := hR_cd.inverse (isUnit_qrFactorR hA)
    simpa only [← nonsing_inv_eq_ringInverse] using hi
  have hcd := (mulCLM (l := n) (m := r) (p := r)).isBoundedBilinearMap.contDiff.contDiffAt.comp A
    (contDiffAt_id.prodMk hR_inv)
  change ContDiffAt ℝ ⊤ (qrFactorQ (n := n) (r := r)) A at hcd
  exact hcd

/-- `Matrix.qrFactorQ` is `C^∞` on `Matrix.fullColRankMatrixSet n r`. -/
theorem contDiffOn_qrFactorQ (n r : ℕ) :
    ContDiffOn ℝ ⊤ (qrFactorQ (n := n) (r := r)) (fullColRankMatrixSet n r) :=
  fun _ hA ↦ (contDiffAt_qrFactorQ hA).contDiffWithinAt

end QRFactors

/-! ### 2. Skew operator `Matrix.qrSkewOp` and exact Fréchet derivative of `Matrix.qrFactorQ` -/

section SkewAndFDeriv

section SkewDef

variable {ι R : Type*}

/-- Skew extraction operator `qrSkewOp M` taking the strictly lower-triangular part `M i j`
(`j < i`) and reflecting it anti-symmetrically above the diagonal (`-M j i` for `i < j`), with
zeros on the diagonal. -/
def qrSkewOp [LT ι] [DecidableLT ι] [Zero R] [Neg R] (M : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if j < i then M i j else if i < j then -M j i else 0

/-- Definitional expansion of `Matrix.qrSkewOp`. -/
theorem qrSkewOp_def [LT ι] [DecidableLT ι] [Zero R] [Neg R] (M : Matrix ι ι R) :
    qrSkewOp M = Matrix.of fun i j ↦ if j < i then M i j else if i < j then -M j i else 0 := rfl

/-- Entrywise evaluation of `Matrix.qrSkewOp`. -/
@[simp, grind =]
theorem qrSkewOp_apply [LT ι] [DecidableLT ι] [Zero R] [Neg R] (M : Matrix ι ι R) (i j : ι) :
    qrSkewOp M i j = if j < i then M i j else if i < j then -M j i else 0 := rfl

/-- `Matrix.qrSkewOp M` is always skew-symmetric: `(qrSkewOp M)ᵀ = -qrSkewOp M`. -/
@[simp]
theorem transpose_qrSkewOp [LinearOrder ι] [AddGroup R] (M : Matrix ι ι R) :
    (qrSkewOp M)ᵀ = -qrSkewOp M := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le]
  · simp
  · simp [hji, not_lt.mpr hji.le]

/-- `Matrix.qrSkewOp` sends `0` to `0`. -/
@[simp]
theorem qrSkewOp_zero [LT ι] [DecidableLT ι] [AddGroup R] :
    qrSkewOp (0 : Matrix ι ι R) = 0 := by
  ext i j
  by_cases hji : j < i
  · simp [hji]
  · by_cases hij : i < j <;> simp [hji, hij]

/-- `Matrix.qrSkewOp` is additive. -/
theorem qrSkewOp_add [LT ι] [DecidableLT ι] [AddCommGroup R] (M₁ M₂ : Matrix ι ι R) :
    qrSkewOp (M₁ + M₂) = qrSkewOp M₁ + qrSkewOp M₂ := by
  ext i j
  by_cases hji : j < i
  · simp [hji]
  · by_cases hij : i < j
    · simp [hji, hij, add_comm]
    · simp [hji, hij]

/-- `Matrix.qrSkewOp` commutes with negation. -/
@[simp]
theorem qrSkewOp_neg [LT ι] [DecidableLT ι] [AddGroup R] (M : Matrix ι ι R) :
    qrSkewOp (-M) = -qrSkewOp M := by
  ext i j
  by_cases hji : j < i
  · simp [hji]
  · by_cases hij : i < j <;> simp [hji, hij]

/-- `Matrix.qrSkewOp` commutes with subtraction. -/
theorem qrSkewOp_sub [LT ι] [DecidableLT ι] [AddCommGroup R] (M₁ M₂ : Matrix ι ι R) :
    qrSkewOp (M₁ - M₂) = qrSkewOp M₁ - qrSkewOp M₂ := by
  rw [sub_eq_add_neg, qrSkewOp_add, qrSkewOp_neg, ← sub_eq_add_neg]

/-- `Matrix.qrSkewOp` commutes with scalar multiplication. -/
theorem qrSkewOp_smul {S : Type*} [Monoid S] [LT ι] [DecidableLT ι] [AddGroup R]
    [DistribMulAction S R] (c : S) (M : Matrix ι ι R) :
    qrSkewOp (c • M) = c • qrSkewOp M := by
  ext i j
  by_cases hji : j < i
  · simp [hji]
  · by_cases hij : i < j <;> simp [hji, hij, smul_neg]

/-- `Matrix.qrSkewOp` annihilates every upper-triangular matrix. -/
theorem qrSkewOp_eq_zero_of_isUpperTriangular [LinearOrder ι] [AddGroup R]
    {M : Matrix ι ι R} (hM : M.IsUpperTriangular) : qrSkewOp M = 0 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ (j < i) := not_lt.mpr hij.le
    have hzero : M j i = 0 := hM hij
    simp [hnot, hij, hzero]
  · simp
  · have hzero : M i j = 0 := hM hji
    simp [hji, hzero]

/-- `Matrix.qrSkewOp` acts as the identity on every real skew-symmetric matrix. -/
theorem qrSkewOp_eq_self_of_transpose_eq_neg [LinearOrder ι] {M : Matrix ι ι ℝ}
    (hM : Mᵀ = -M) : qrSkewOp M = M := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ (j < i) := not_lt.mpr hij.le
    have hsym : M j i = -M i j := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM i) j
    simp [hnot, hij, hsym]
  · have hii : M i i = -M i i := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM i) i
    simp [show M i i = 0 by linarith]
  · simp [hji]

end SkewDef

/-- Continuous linear map giving the Fréchet derivative of `Matrix.qrFactorQ` at `A`:
`H ↦ (1 - Q * Qᵀ) * H * R⁻¹ + Q * qrSkewOp (Qᵀ * H * R⁻¹)`, where `Q = qrFactorQ A` and
`R = qrFactorR A`. -/
noncomputable def qrFDerivCLM {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix (Fin n) (Fin r) ℝ :=
  let Q := qrFactorQ A
  let R := qrFactorR A
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (1 - Q * Qᵀ) * H * R⁻¹ + Q * qrSkewOp (Qᵀ * H * R⁻¹)
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, qrSkewOp_add]
        abel
      map_smul' := fun c H ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, qrSkewOp_smul, RingHom.id_apply, smul_add] }

/-- Definitional expansion of `Matrix.qrFDerivCLM`. -/
theorem qrFDerivCLM_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    qrFDerivCLM A =
      let Q := qrFactorQ A
      let R := qrFactorR A
      LinearMap.toContinuousLinearMap
        { toFun := fun H : Matrix (Fin n) (Fin r) ℝ ↦
            (1 - Q * Qᵀ) * H * R⁻¹ + Q * qrSkewOp (Qᵀ * H * R⁻¹)
          map_add' := fun H₁ H₂ ↦ by
            simp only [Matrix.mul_add, Matrix.add_mul, qrSkewOp_add]
            abel
          map_smul' := fun c H ↦ by
            simp only [Matrix.mul_smul, Matrix.smul_mul, qrSkewOp_smul, RingHom.id_apply,
              smul_add] } := rfl

/-- Evaluation formula for `Matrix.qrFDerivCLM`. -/
@[simp, grind =]
theorem qrFDerivCLM_apply {n r : ℕ} (A H : Matrix (Fin n) (Fin r) ℝ) :
    qrFDerivCLM A H =
      (1 - qrFactorQ A * (qrFactorQ A)ᵀ) * H * (qrFactorR A)⁻¹ +
        qrFactorQ A * qrSkewOp ((qrFactorQ A)ᵀ * H * (qrFactorR A)⁻¹) := rfl

/-- Exact Fréchet derivative of `Matrix.qrFactorQ` on `Matrix.fullColRankMatrixSet n r`:
`HasFDerivAt qrFactorQ (qrFDerivCLM A) A`. -/
theorem hasFDerivAt_qrFactorQ {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) :
    HasFDerivAt (qrFactorQ (n := n) (r := r)) (qrFDerivCLM A) A := by
  set Q := qrFactorQ A
  set R := qrFactorR A
  have hQ_diff : DifferentiableAt ℝ (qrFactorQ (n := n) (r := r)) A :=
    (contDiffAt_qrFactorQ hA).differentiableAt (by simp)
  have hR_diff : DifferentiableAt ℝ (qrFactorR (n := n) (r := r)) A :=
    (contDiffAt_qrFactorR hA).differentiableAt (by simp)
  set DQ := fderiv ℝ (qrFactorQ (n := n) (r := r)) A
  set DR := fderiv ℝ (qrFactorR (n := n) (r := r)) A
  have hopen : fullColRankMatrixSet n r ∈ nhds A := (isOpen_fullColRankMatrixSet n r).mem_nhds hA
  -- 1. Differentiate `qrFactorQ B * qrFactorR B = B`.
  have hQR_fd :=
    ((mulCLM (l := n) (m := r) (p := r)).isBoundedBilinearMap.hasFDerivAt (Q, R)).comp A
      (hQ_diff.hasFDerivAt.prodMk hR_diff.hasFDerivAt)
  change HasFDerivAt (fun B ↦ mulCLM (qrFactorQ B) (qrFactorR B)) _ A at hQR_fd
  have hQR_ev : (fun B ↦ mulCLM (qrFactorQ B) (qrFactorR B)) =ᶠ[nhds A] id :=
    Filter.eventually_of_mem hopen fun B hB ↦ by
      dsimp only
      rw [mulCLM_apply]
      exact qrFactorQ_mul_qrFactorR hB
  have hQR_eq := (hQR_fd.congr_of_eventuallyEq hQR_ev.symm).unique (hasFDerivAt_id A)
  -- 2. Differentiate `(qrFactorQ B)ᵀ * qrFactorQ B = 1`.
  have hQt_diff : HasFDerivAt (fun B ↦ (qrFactorQ B)ᵀ)
      ((transposeCLM (m := n) (n := r)).comp DQ) A :=
    (transposeCLM (m := n) (n := r)).hasFDerivAt.comp A hQ_diff.hasFDerivAt
  have hQtQ_fd :=
    ((mulCLM (l := r) (m := n) (p := r)).isBoundedBilinearMap.hasFDerivAt (Qᵀ, Q)).comp A
      (hQt_diff.prodMk hQ_diff.hasFDerivAt)
  change HasFDerivAt (fun B ↦ mulCLM (qrFactorQ B)ᵀ (qrFactorQ B)) _ A at hQtQ_fd
  have hQtQ_ev : (fun B ↦ mulCLM (qrFactorQ B)ᵀ (qrFactorQ B)) =ᶠ[nhds A] fun _ ↦ 1 :=
    Filter.eventually_of_mem hopen fun B hB ↦ by
      dsimp only
      rw [mulCLM_apply]
      exact isOrthonormalCols_iff.mp
        (mem_stiefelMatrixSet_iff.mp (qrFactorQ_mem_stiefelMatrixSet hB))
  have hQtQ_eq := (hQtQ_fd.congr_of_eventuallyEq hQtQ_ev.symm).unique (hasFDerivAt_const _ A)
  -- 3. `DR H` is upper triangular for every `H`.
  have hDR_tri : ∀ H : Matrix (Fin n) (Fin r) ℝ, (DR H).IsUpperTriangular := by
    intro H i j hji
    let coord : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hcoord_fd : HasFDerivAt (fun B ↦ qrFactorR B i j) (coord.comp DR) A :=
      coord.hasFDerivAt.comp A hR_diff.hasFDerivAt
    have hcoord_ev : (fun B ↦ qrFactorR B i j) =ᶠ[nhds A] fun _ ↦ 0 :=
      Filter.eventually_of_mem hopen fun B hB ↦ isUpperTriangular_qrFactorR hB hji
    have hzero :=
      (hcoord_fd.congr_of_eventuallyEq hcoord_ev.symm).unique (hasFDerivAt_const (0 : ℝ) A)
    exact congrArg (fun f : Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ ↦ f H) hzero
  have hQtQ : Qᵀ * Q = 1 :=
    isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp (qrFactorQ_mem_stiefelMatrixSet hA))
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp (isUnit_qrFactorR hA)
  let _ : Invertible R := invertibleOfIsUnitDet R hR_det
  have hR_inv_tri : R⁻¹.IsUpperTriangular :=
    blockTriangular_inv_of_blockTriangular (isUpperTriangular_qrFactorR hA)
  -- 4. Solve for `DQ H`.
  have hDQ_eq : DQ = qrFDerivCLM A := by
    ext H i j
    have h1 : Q * DR H + DQ H * R = H := by
      have harg := congrArg
        (fun L : Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix (Fin n) (Fin r) ℝ ↦ L H) hQR_eq
      change Q * DR H + DQ H * R = H at harg
      exact harg
    have h2 : Qᵀ * DQ H + (DQ H)ᵀ * Q = 0 := by
      have harg := congrArg
        (fun L : Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ ↦ L H) hQtQ_eq
      change Qᵀ * DQ H + (DQ H)ᵀ * Q = 0 at harg
      exact harg
    have hS_skew : (Qᵀ * DQ H)ᵀ = -(Qᵀ * DQ H) := by
      rw [transpose_mul, transpose_transpose]
      exact eq_neg_of_add_eq_zero_right h2
    have hproj1 : (1 - Q * Qᵀ) * DQ H = (1 - Q * Qᵀ) * H * R⁻¹ := by
      have hmul := congrArg (fun M ↦ (1 - Q * Qᵀ) * M * R⁻¹) h1
      have hvan : (1 - Q * Qᵀ) * Q = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQtQ, Matrix.mul_one, sub_self]
      calc (1 - Q * Qᵀ) * DQ H
          = (1 - Q * Qᵀ) * (DQ H * R) * R⁻¹ := by
            simp only [Matrix.mul_assoc, mul_nonsing_inv R hR_det, Matrix.mul_one]
        _ = (1 - Q * Qᵀ) * (Q * DR H + DQ H * R) * R⁻¹ := by
            rw [Matrix.mul_add, ← Matrix.mul_assoc (1 - Q * Qᵀ) Q, hvan, Matrix.zero_mul,
              zero_add]
        _ = (1 - Q * Qᵀ) * H * R⁻¹ := hmul
    have hgram_H : Qᵀ * DQ H + DR H * R⁻¹ = Qᵀ * H * R⁻¹ := by
      have hmul := congrArg (fun M ↦ Qᵀ * M * R⁻¹) h1
      calc Qᵀ * DQ H + DR H * R⁻¹
          = (Qᵀ * Q) * DR H * R⁻¹ + Qᵀ * (DQ H * R) * R⁻¹ := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_assoc Qᵀ (DQ H * R) R⁻¹,
              Matrix.mul_assoc (DQ H) R R⁻¹, mul_nonsing_inv R hR_det, Matrix.mul_one, add_comm]
        _ = Qᵀ * (Q * DR H + DQ H * R) * R⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Qᵀ * H * R⁻¹ := hmul
    have hS_eq : Qᵀ * DQ H = qrSkewOp (Qᵀ * H * R⁻¹) := by
      rw [← hgram_H, qrSkewOp_add,
        qrSkewOp_eq_zero_of_isUpperTriangular ((hDR_tri H).mul hR_inv_tri),
        add_zero, qrSkewOp_eq_self_of_transpose_eq_neg hS_skew]
    have hsplit : DQ H = (1 - Q * Qᵀ) * DQ H + Q * (Qᵀ * DQ H) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_add_cancel]
    rw [hsplit, hproj1, hS_eq]
    rfl
  rw [← hDQ_eq]
  exact hQ_diff.hasFDerivAt

/-- Explicit Fréchet derivative formula for `Matrix.qrFactorQ` on `Matrix.fullColRankMatrixSet n r`.
-/
theorem fderiv_qrFactorQ_apply {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) (H : Matrix (Fin n) (Fin r) ℝ) :
    fderiv ℝ (qrFactorQ (n := n) (r := r)) A H =
      (1 - qrFactorQ A * (qrFactorQ A)ᵀ) * H * (qrFactorR A)⁻¹ +
        qrFactorQ A * qrSkewOp ((qrFactorQ A)ᵀ * H * (qrFactorR A)⁻¹) := by
  rw [(hasFDerivAt_qrFactorQ hA).fderiv, qrFDerivCLM_apply]

/-- Specialization of the Fréchet derivative of `Matrix.qrFactorQ` at a Stiefel matrix
`Q ∈ stiefelMatrixSet (Fin n) (Fin r)`:
`fderiv ℝ qrFactorQ Q H = (1 - Q * Qᵀ) * H + Q * qrSkewOp (Qᵀ * H)`. -/
theorem fderiv_qrFactorQ_of_mem_stiefelMatrixSet {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) (H : Matrix (Fin n) (Fin r) ℝ) :
    fderiv ℝ (qrFactorQ (n := n) (r := r)) Q H =
      (1 - Q * Qᵀ) * H + Q * qrSkewOp (Qᵀ * H) := by
  rw [fderiv_qrFactorQ_apply (stiefelMatrixSet_subset_fullColRankMatrixSet n r hQ),
    qrFactorQ_of_mem_stiefelMatrixSet hQ, qrFactorR_of_mem_stiefelMatrixSet hQ,
    inv_one, Matrix.mul_one, Matrix.mul_one]

/-- On the Stiefel tangent subspace `stiefelTangentSubspace Q`
(`Q ∈ stiefelMatrixSet (Fin n) (Fin r)`), the Fréchet derivative of `Matrix.qrFactorQ` at `Q` acts
as the identity: `fderiv ℝ qrFactorQ Q H = H`. -/
theorem fderiv_qrFactorQ_of_mem_stiefelTangentSubspace {n r : ℕ}
    {Q H : Matrix (Fin n) (Fin r) ℝ} (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hH : H ∈ stiefelTangentSubspace Q) :
    fderiv ℝ (qrFactorQ (n := n) (r := r)) Q H = H := by
  have hskew : (Qᵀ * H)ᵀ = -(Qᵀ * H) := by
    rw [transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (mem_stiefelTangentSubspace_iff.mp hH)
  rw [fderiv_qrFactorQ_of_mem_stiefelMatrixSet hQ H,
    qrSkewOp_eq_self_of_transpose_eq_neg hskew, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, sub_add_cancel]

end SkewAndFDeriv

/-! ### 3. Uniform first-order Taylor bound on compact subsets -/

section TaylorBound

private noncomputable def matToEuc (n r : ℕ) :
    Matrix (Fin n) (Fin r) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin r) where
  toFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' A := by
    rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    norm_cast

/-- **Uniform first-order Taylor remainder bound** for the thin QR retraction `Matrix.qrFactorQ`
on any compact subset `K ⊆ fullColRankMatrixSet n r`: there exist `δ > 0` and `C > 0` such that
whenever `A ∈ K` and `‖H‖ ≤ δ` (in the Frobenius norm), `A + H ∈ fullColRankMatrixSet n r` and
`‖qrFactorQ (A + H) - qrFactorQ A - fderiv ℝ qrFactorQ A H‖ ≤ C * ‖H‖ ^ 2`. -/
theorem exists_qrFactorQ_taylor_bound {n r : ℕ} {K : Set (Matrix (Fin n) (Fin r) ℝ)}
    (hK : IsCompact K) (hK_sub : K ⊆ fullColRankMatrixSet n r) :
    ∃ δ > 0, ∃ C > 0, ∀ A ∈ K, ∀ H : Matrix (Fin n) (Fin r) ℝ, ‖H‖ ≤ δ →
      A + H ∈ fullColRankMatrixSet n r ∧
        ‖qrFactorQ (A + H) - qrFactorQ A - fderiv ℝ (qrFactorQ (n := n) (r := r)) A H‖ ≤
          C * ‖H‖ ^ 2 := by
  have hopen : IsOpen (fullColRankMatrixSet n r) := isOpen_fullColRankMatrixSet n r
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_cthickening_subset_open hopen hK_sub
  have hKc : IsCompact (Metric.cthickening δ K) := hK.cthickening
  let e : Matrix (Fin n) (Fin r) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin r) := matToEuc n r
  let eC : Matrix (Fin n) (Fin r) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) :=
    e.toContinuousLinearEquiv
  let U_euc : Set (EuclideanSpace ℝ (Fin n × Fin r)) := eC.symm ⁻¹' fullColRankMatrixSet n r
  have hU_open : IsOpen U_euc := hopen.preimage e.symm.continuous
  let qEuc : EuclideanSpace ℝ (Fin n × Fin r) → EuclideanSpace ℝ (Fin n × Fin r) :=
    fun x ↦ eC (qrFactorQ (eC.symm x))
  have hcd_euc : ContDiffOn ℝ ⊤ qEuc U_euc := fun x hx ↦
    (((eC : Matrix (Fin n) (Fin r) ℝ →L[ℝ]
        EuclideanSpace ℝ (Fin n × Fin r)).contDiff.contDiffAt.comp
      (eC.symm x) (contDiffAt_qrFactorQ hx)).comp x
      (eC.symm : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ]
        Matrix (Fin n) (Fin r) ℝ).contDiff.contDiffAt).contDiffWithinAt
  have hf1 : ContDiffOn ℝ 2 (fderiv ℝ qEuc) U_euc := hcd_euc.fderiv_of_isOpen hU_open (by simp)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ qEuc)) U_euc :=
    hf1.continuousOn_fderiv_of_isOpen hU_open (by simp)
  have hKc_euc : IsCompact (e '' Metric.cthickening δ K) := hKc.image e.continuous
  have hKc_sub : e '' Metric.cthickening δ K ⊆ U_euc := by
    rintro _ ⟨B, hB, rfl⟩
    have hB' : eC.symm (e B) = B := e.left_inv B
    change eC.symm (e B) ∈ fullColRankMatrixSet n r
    rw [hB']
    exact hthick hB
  obtain ⟨M₀, hM₀⟩ := hKc_euc.exists_bound_of_continuousOn (hf2.norm.mono hKc_sub)
  let C : ℝ := max M₀ 0 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨δ, hδ_pos, C, hC_pos, fun A hA H hH ↦ ?_⟩
  have hball_cthick : Metric.closedBall A ‖H‖ ⊆ Metric.cthickening δ K := fun B hB ↦ by
    have hBA : dist B A ≤ δ := (Metric.mem_closedBall.mp hB).trans hH
    exact Metric.mem_cthickening_of_dist_le B A δ K hA hBA
  have hball_sub : Metric.closedBall A ‖H‖ ⊆ fullColRankMatrixSet n r :=
    hball_cthick.trans hthick
  have hAH_ball : A + H ∈ Metric.closedBall A ‖H‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hAH_mem : A + H ∈ fullColRankMatrixSet n r := hball_sub hAH_ball
  refine ⟨hAH_mem, ?_⟩
  let x : EuclideanSpace ℝ (Fin n × Fin r) := e A
  let h : EuclideanSpace ℝ (Fin n × Fin r) := e H
  have hball_euc_sub_Kc : Metric.closedBall x ‖h‖ ⊆ e '' Metric.cthickening δ K := fun y hy ↦ by
    have hy' : e.symm y ∈ Metric.closedBall A ‖H‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have heq : e.symm y - A = e.symm (y - x) := by
        rw [map_sub]
        simp [x]
      rw [heq, e.symm.norm_map]
      simpa [h, e.norm_map] using hy
    exact ⟨e.symm y, hball_cthick hy', e.right_inv y⟩
  have hball_euc_sub : Metric.closedBall x ‖h‖ ⊆ U_euc := hball_euc_sub_Kc.trans hKc_sub
  have hconv : Convex ℝ (Metric.closedBall x ‖h‖) := convex_closedBall x ‖h‖
  have hx_cb : x ∈ Metric.closedBall x ‖h‖ := Metric.mem_closedBall_self (norm_nonneg h)
  have hxh_cb : x + h ∈ Metric.closedBall x ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hdf_diff : ∀ y ∈ Metric.closedBall x ‖h‖,
      DifferentiableAt ℝ (fderiv ℝ qEuc) y := fun y hy ↦
    (hf1.contDiffAt (hU_open.mem_nhds (hball_euc_sub hy))).differentiableAt (by simp)
  have hdf_bound : ∀ y ∈ Metric.closedBall x ‖h‖,
      ‖fderiv ℝ (fderiv ℝ qEuc) y‖ ≤ C := fun y hy ↦ by
    have h1 := hM₀ y (hball_euc_sub_Kc hy)
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (by linarith [le_max_left M₀ 0]))
  have hdf_lip : ∀ y ∈ Metric.closedBall x ‖h‖,
      ‖fderiv ℝ qEuc y - fderiv ℝ qEuc x‖ ≤ C * ‖h‖ := fun y hy ↦ by
    have hstep := hconv.norm_image_sub_le_of_norm_fderiv_le hdf_diff hdf_bound hx_cb hy
    have hyx : ‖y - x‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hy
    exact hstep.trans (mul_le_mul_of_nonneg_left hyx hC_pos.le)
  have hQ_diff : ∀ y ∈ Metric.closedBall x ‖h‖, DifferentiableAt ℝ qEuc y := fun y hy ↦
    (hcd_euc.contDiffAt (hU_open.mem_nhds (hball_euc_sub hy))).differentiableAt (by simp)
  have htaylor := hconv.norm_image_sub_le_of_norm_fderiv_le' hQ_diff hdf_lip hx_cb hxh_cb
  have hA_mem : A ∈ fullColRankMatrixSet n r := hK_sub hA
  have hfd_euc : HasFDerivAt qEuc
      ((eC : Matrix (Fin n) (Fin r) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r)).comp
        ((qrFDerivCLM A).comp
          (eC.symm : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] Matrix (Fin n) (Fin r) ℝ))) x := by
    have hqr := hasFDerivAt_qrFactorQ hA_mem
    have hqr' : HasFDerivAt (fun y ↦ qrFactorQ (eC.symm y))
        ((qrFDerivCLM A).comp
          (eC.symm : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] Matrix (Fin n) (Fin r) ℝ)) x := by
      have hsymm_x : eC.symm x = A := e.left_inv A
      have hqr_x : HasFDerivAt (qrFactorQ (n := n) (r := r)) (qrFDerivCLM A) (eC.symm x) := by
        rwa [hsymm_x]
      exact hqr_x.comp x
        (eC.symm : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] Matrix (Fin n) (Fin r) ℝ).hasFDerivAt
    exact (eC : Matrix (Fin n) (Fin r) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r)).hasFDerivAt.comp
      x hqr'
  have hf_eq : fderiv ℝ qEuc x h = e (fderiv ℝ (qrFactorQ (n := n) (r := r)) A H) := by
    rw [hfd_euc.fderiv, (hasFDerivAt_qrFactorQ hA_mem).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h, eC]
    exact congrArg (fun M ↦ e (qrFDerivCLM A M)) (e.left_inv H)
  have hdiff_eq :
      e (qrFactorQ (A + H) - qrFactorQ A - fderiv ℝ (qrFactorQ (n := n) (r := r)) A H) =
        qEuc (x + h) - qEuc x - fderiv ℝ qEuc x h := by
    rw [map_sub, map_sub, hf_eq]
    have hxh : eC.symm (x + h) = A + H := by
      change e.symm (e A + e H) = A + H
      rw [← map_add, e.symm_apply_apply]
    have hx_id : eC.symm x = A := e.left_inv A
    dsimp only [qEuc]
    rw [hxh, hx_id]
    rfl
  rw [← e.norm_map, hdiff_eq]
  simpa only [add_sub_cancel_left, h, e.norm_map, sq, mul_assoc] using htaylor

end TaylorBound

/-! ### 4. `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Nontrivial witness for `Matrix.qrSkewOp` on `Matrix (Fin 2) (Fin 2) ℝ`:
skew-symmetrization maps a non-skew matrix to a nonzero skew-symmetric matrix and annihilates a
nonzero upper-triangular matrix. -/
theorem qrSkewOp_witness_fin2_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 5 else 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    qrSkewOp M ≠ 0 ∧ (qrSkewOp M)ᵀ = -qrSkewOp M ∧
      U ≠ 0 ∧ U.IsUpperTriangular ∧ qrSkewOp U = 0 := by
  intro M U
  have hM_ne : qrSkewOp M ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun (congr_fun h0 1) 0
    simp [M] at h10
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [U] at h00
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by
    have hnot : ¬ (i ≤ j) := not_le.mpr hij
    simp [U, hnot]
  exact ⟨hM_ne, transpose_qrSkewOp M, hU_ne, hU_tri, qrSkewOp_eq_zero_of_isUpperTriangular hU_tri⟩

/-- Concrete `[Nontrivial]` positive, negative, and derivative witnesses for smooth thin QR on
`Matrix (Fin 2) (Fin 1) ℝ`:
* `A = (3, 4)ᵀ ∈ fullColRankMatrixSet 2 1`, `qrFactorR A = [[5]]`, `qrFactorQ A = (3/5, 4/5)ᵀ`,
  and for the orthogonal direction `H = (-4, 3)ᵀ`, `fderiv ℝ qrFactorQ A H = (1/5) • H`.
* `0 ∉ fullColRankMatrixSet 2 1`.
* For `Q = (1, 0)ᵀ ∈ stiefelMatrixSet (Fin 2) (Fin 1)` and
  `E = (0, 1)ᵀ ∈ stiefelTangentSubspace Q`,
  `fderiv ℝ qrFactorQ Q E = E` while `fderiv ℝ qrFactorQ Q Q = 0`. -/
theorem qrSmooth_witness_fin2_fin1 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else 4
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -4 else 3
    let Q₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let E₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    A ∈ fullColRankMatrixSet 2 1 ∧
      (0 : Matrix (Fin 2) (Fin 1) ℝ) ∉ fullColRankMatrixSet 2 1 ∧
      qrFactorR A = Matrix.of (fun _ _ : Fin 1 ↦ (5 : ℝ)) ∧
      qrFactorQ A = Matrix.of (fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5) ∧
      fderiv ℝ (qrFactorQ (n := 2) (r := 1)) A H = (1 / 5 : ℝ) • H ∧
      Q₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      E₀ ∈ stiefelTangentSubspace Q₀ ∧
      fderiv ℝ (qrFactorQ (n := 2) (r := 1)) Q₀ E₀ = E₀ ∧
      fderiv ℝ (qrFactorQ (n := 2) (r := 1)) Q₀ Q₀ = 0 := by
  intro A H Q₀ E₀
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (5 : ℝ)
  have hQ : Q ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hR_tri : R.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i; fin_cases j; simp at hij
  have hR_pos : ∀ i : Fin 1, 0 < R i i := fun i ↦ by
    fin_cases i; simp [R]
  have hA_eq : A = Q * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, R, Matrix.mul_apply]
  have hR_eq : qrFactorR A = R := qrFactorR_eq_of_qr hQ hR_tri hR_pos hA_eq
  have hQ_eq : qrFactorQ A = Q := qrFactorQ_eq_of_qr hQ hR_tri hR_pos hA_eq
  have hA_mem : A ∈ fullColRankMatrixSet 2 1 := by
    rw [hA_eq]
    exact mul_mem_fullColRankMatrixSet_of_isUnit
      (stiefelMatrixSet_subset_fullColRankMatrixSet 2 1 hQ)
      ((isUnit_iff_isUnit_det R).mpr (by
        rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
        simp [R]))
  have h0_not : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∉ fullColRankMatrixSet 2 1 := fun h0 ↦ by
    have hrk := mem_fullColRankMatrixSet_iff_rank_eq.mp h0
    simp at hrk
  have hf_AH : fderiv ℝ (qrFactorQ (n := 2) (r := 1)) A H = (1 / 5 : ℝ) • H := by
    rw [fderiv_qrFactorQ_apply hA_mem H, hQ_eq, hR_eq]
    have hR_inv : R⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 5 : ℝ)) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [R, Matrix.mul_apply]
    have hQtH : Qᵀ * H = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [Q, H, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hQtH' : Qᵀ * (H * R⁻¹) = 0 := by
      rw [← Matrix.mul_assoc, hQtH, Matrix.zero_mul]
    rw [Matrix.mul_assoc ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q * Qᵀ),
      Matrix.mul_assoc Qᵀ H, hQtH', qrSkewOp_zero, Matrix.mul_zero, add_zero,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Q Qᵀ, hQtH',
      Matrix.mul_zero, sub_zero, hR_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply] <;> ring
  have hQ₀ : Q₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Q₀, Matrix.mul_apply]
  have hE₀ : E₀ ∈ stiefelTangentSubspace Q₀ := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Q₀, E₀, Matrix.mul_apply, Function.swap]
  have hf_Q₀E₀ : fderiv ℝ (qrFactorQ (n := 2) (r := 1)) Q₀ E₀ = E₀ :=
    fderiv_qrFactorQ_of_mem_stiefelTangentSubspace hQ₀ hE₀
  have hf_Q₀Q₀ : fderiv ℝ (qrFactorQ (n := 2) (r := 1)) Q₀ Q₀ = 0 := by
    rw [fderiv_qrFactorQ_of_mem_stiefelMatrixSet hQ₀ Q₀]
    have hQtQ : Q₀ᵀ * Q₀ = 1 :=
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ₀)
    have hskew1 : qrSkewOp (Q₀ᵀ * Q₀) = 0 := by
      rw [hQtQ]
      exact qrSkewOp_eq_zero_of_isUpperTriangular blockTriangular_one
    rw [hskew1, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hQtQ, Matrix.mul_one, sub_self]
  exact ⟨hA_mem, h0_not, hR_eq, hQ_eq, hf_AH, hQ₀, hE₀, hf_Q₀E₀, hf_Q₀Q₀⟩

end Witnesses

end Matrix
