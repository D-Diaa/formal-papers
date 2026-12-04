/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Hollowing
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SymmetricDavisKahan
public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Diagonal-Deletion Spectral Initialization and Higher-Order Orthogonal Iteration (HOOI)

Diagonal-deletion spectral initialization (`Matrix.diagDeletionGram`, `Matrix.diagDeletionFactor`,
`Matrix.diagDeletionFactors`), sequential Gauss--Seidel Higher-Order Orthogonal Iteration updates
(`Matrix.hooiStepMatrix`, `Matrix.hooiStepFactor`, `Matrix.hooiPrefixStep`, `Matrix.hooiSweep`,
`Matrix.hooiIter`, `Matrix.hooiFactors`), dual Eckart--Young projection maximality, and monotone
Frobenius core-norm ascent inside `namespace Matrix`.

## Main declarations

* `Matrix.diagDeletionGram`, `Matrix.diagDeletionFactor`, `Matrix.diagDeletionFactors`:
  diagonal-deleted Gram matrices and top-`min (r k) (n k)` eigenvector initializations.
* `Matrix.hooiStepMatrix`, `Matrix.hooiStepFactor`, `Matrix.hooiPrefixStep`, `Matrix.hooiSweep`,
  `Matrix.hooiIter`, `Matrix.hooiFactors`, `Matrix.hooiIter_succ_apply`: matricized HOOI
  contraction, top left singular basis update factor, sequential Gauss--Seidel sweep, and
  iterated HOOI sequence.
* `Matrix.IsTopLeftSingularBasis.le_frobenius_norm_transpose_mul`,
  `Matrix.frobenius_norm_transpose_hooiStepFactor_mul_ge`,
  `Matrix.hooiPrefixStep_succ_core_frobeniusNorm_mono`,
  `Matrix.hooiPrefixStep_core_frobeniusNorm_mono`, `Matrix.hooiSweep_core_frobeniusNorm_mono`,
  `Matrix.hooi_core_frobeniusNorm_mono`, `Matrix.hooiFactors_core_frobeniusNorm_mono`:
  dual Eckart--Young projection maximality and monotone Frobenius core-norm ascent.
* `Matrix.hooiFactors_one_step_exact_fin_three_witness`: `Fin 3` rank-1 witness demonstrating
  exact one-step HOOI core recovery (`‖core(0)‖_F < ‖core(1)‖_F = ‖T‖_F`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Frobenius Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm, Matrix.trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_modeUnfold_eq {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → ℝ) :
    ‖modeUnfold k A‖ = frobeniusNorm A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [sq_frobeniusNorm, frobeniusInner_def, frobenius_norm_sq_eq_sum_sq,
    ← Fintype.sum_prod_type']
  let e : ((j : Fin d) → Fin (n j)) ≃ Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    Equiv.piSplitAt k (fun j ↦ Fin (n j))
  refine (Fintype.sum_equiv e _ _ fun θ ↦ ?_).symm
  have hθ : (fun j ↦ if h : j = k then h ▸ (e θ).1 else (e θ).2 ⟨j, h⟩) = θ :=
    funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp [e]
      · simp [e, hj]
  simp only [modeUnfold_apply, hθ, sq]

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobenius_norm_one_sub_proj_mul_add_transpose_mul {m n r : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (A : Matrix m n ℝ) :
    ‖(1 - U * Uᵀ) * A‖ ^ 2 + ‖Uᵀ * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hUUt : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hUUt, sub_self, sub_zero]
  have hsymm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hgram : ((1 - U * Uᵀ) * A)ᵀ * ((1 - U * Uᵀ) * A) =
      Aᵀ * A - (Uᵀ * A)ᵀ * (Uᵀ * A) := by
    calc ((1 - U * Uᵀ) * A)ᵀ * ((1 - U * Uᵀ) * A)
        = Aᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * A := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * (1 - U * Uᵀ) * A := by rw [hsymm, hidem]
      _ = Aᵀ * A - (Uᵀ * A)ᵀ * (Uᵀ * A) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    frobenius_norm_sq_eq_trace_transpose_mul, hgram, Matrix.trace_sub, sub_add_cancel]

end PrivateHelpers

/-! ### 1. Diagonal-Deletion Spectral Initialization -/

section DiagonalDeletion

/-- Diagonal-deleted Gram matrix `((modeUnfold k T) * (modeUnfold k T)ᵀ).hollow` along mode `k`.
-/
def diagDeletionGram {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) : Matrix (Fin (n k)) (Fin (n k)) ℝ :=
  ((modeUnfold k T) * (modeUnfold k T)ᵀ).hollow

/-- Definitional expansion of `Matrix.diagDeletionGram`. -/
theorem diagDeletionGram_def {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) :
    diagDeletionGram k T = ((modeUnfold k T) * (modeUnfold k T)ᵀ).hollow := by rfl

/-- Entrywise evaluation of `Matrix.diagDeletionGram`. -/
theorem diagDeletionGram_apply {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (i j : Fin (n k)) :
    diagDeletionGram k T i j = ((modeUnfold k T) * (modeUnfold k T)ᵀ).hollow i j := by rfl

@[simp] theorem diagDeletionGram_diag {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (i : Fin (n k)) :
    diagDeletionGram k T i i = 0 := by
  rw [diagDeletionGram_def, hollow_apply_diag]

/-- `Matrix.diagDeletionGram k T` is symmetric (`IsSymm`). -/
theorem isSymm_diagDeletionGram {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) : (diagDeletionGram k T).IsSymm := by
  have hsym : ((modeUnfold k T) * (modeUnfold k T)ᵀ).IsSymm := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_mul_conjTranspose_self (modeUnfold k T)).isSymm
  exact hsym.hollow

/-- `Matrix.diagDeletionGram k T` is Hermitian. -/
theorem isHermitian_diagDeletionGram {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) : (diagDeletionGram k T).IsHermitian := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (isSymm_diagDeletionGram k T).eq

/-- Mode-`k` diagonal-deletion spectral initialization factor of rank `min (r k) (n k)`, built
from `topEigenvectorBasis (diagDeletionGram k T) (r k)` reindexed across `Fintype.card_fin`. -/
noncomputable def diagDeletionFactor {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  (topEigenvectorBasis (diagDeletionGram k T) (r k)).submatrix id
    (Fin.cast (congrArg (min (r k)) (Fintype.card_fin (n k)).symm))

/-- Definitional expansion of `Matrix.diagDeletionFactor`. -/
theorem diagDeletionFactor_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    diagDeletionFactor T r k =
      (topEigenvectorBasis (diagDeletionGram k T) (r k)).submatrix id
        (Fin.cast (congrArg (min (r k)) (Fintype.card_fin (n k)).symm)) := by rfl

/-- `diagDeletionFactor T r k` is a top-`min (r k) (n k)` eigenvector basis of
`diagDeletionGram k T`. -/
theorem isTopEigenvectorBasis_diagDeletionFactor {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    IsTopEigenvectorBasis (diagDeletionGram k T) (min (r k) (n k))
      (diagDeletionFactor T r k) := by
  rw [diagDeletionFactor_def]
  exact (isTopEigenvectorBasis_topEigenvectorBasis (isHermitian_diagDeletionGram k T)
    (r k)).submatrix_cast (congrArg (min (r k)) (Fintype.card_fin (n k)))

/-- `diagDeletionFactor T r k` has orthonormal columns. -/
theorem isOrthonormalCols_diagDeletionFactor {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    (diagDeletionFactor T r k).IsOrthonormalCols :=
  (isTopEigenvectorBasis_diagDeletionFactor T r k).isOrthonormalCols

/-- Family of all-mode diagonal-deletion initialization factors. -/
noncomputable def diagDeletionFactors {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) :
    (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  diagDeletionFactor T r

/-- Definitional expansion of `Matrix.diagDeletionFactors`. -/
theorem diagDeletionFactors_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) :
    diagDeletionFactors T r = diagDeletionFactor T r := by rfl

@[simp] theorem diagDeletionFactors_apply {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    diagDeletionFactors T r k = diagDeletionFactor T r k := by rfl

/-- Every factor in `Matrix.diagDeletionFactors` has orthonormal columns. -/
theorem isOrthonormalCols_diagDeletionFactors {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    (diagDeletionFactors T r k).IsOrthonormalCols :=
  isOrthonormalCols_diagDeletionFactor T r k

end DiagonalDeletion

/-! ### 2. Sequential HOOI Updates and Monotone Core-Norm Ascent -/

section HOOI

/-- Mode-`k` HOOI matricized contraction `(modeUnfold k T) * (⨂_{j ≠ k} U_j)`. -/
def hooiStepMatrix {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (T : ((j : Fin d) → Fin (n j)) → ℝ)
    {s : Fin d → ℕ} (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (s j)) ℝ :=
  modeUnfold k T * modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ U j.1)

/-- Definitional expansion of `Matrix.hooiStepMatrix`. -/
theorem hooiStepMatrix_def {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    hooiStepMatrix k T U =
      modeUnfold k T * modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ U j.1) := by rfl

/-- `Matrix.hooiStepMatrix k T U` depends only on the mode factors `U j` for `j ≠ k`. -/
theorem hooiStepMatrix_congr {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    {U V : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ}
    (hUV : ∀ j : Fin d, j ≠ k → U j = V j) :
    hooiStepMatrix k T U = hooiStepMatrix k T V := by
  rw [hooiStepMatrix_def, hooiStepMatrix_def]
  have hfun : (fun j : {j : Fin d // j ≠ k} ↦ U j.1) =
      (fun j : {j : Fin d // j ≠ k} ↦ V j.1) :=
    funext fun j ↦ hUV j.1 j.2
  rw [hfun]

/-- Updating mode `k` of `U` leaves `Matrix.hooiStepMatrix k T U` unchanged. -/
@[simp] theorem hooiStepMatrix_update_self {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ)
    (M : Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    hooiStepMatrix k T (Function.update U k M) = hooiStepMatrix k T U :=
  hooiStepMatrix_congr k T fun _ hj ↦ Function.update_of_ne hj M U

/-- Contracting `hooiStepMatrix k T U` on the left by `(U k)ᵀ` recovers the mode-`k` unfolding
of the all-mode core contraction `multilinearContract (fun j ↦ (U j)ᵀ) T`. -/
theorem transpose_mul_hooiStepMatrix {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    (U k)ᵀ * hooiStepMatrix k T U =
      modeUnfold k (multilinearContract (fun j ↦ (U j)ᵀ) T) := by
  rw [hooiStepMatrix_def, modeUnfold_multilinearContract, modeKronOp_transpose, Matrix.mul_assoc]
  simp only [Matrix.transpose_transpose]

/-- Exact Gram matrix identity for `Matrix.hooiStepMatrix k T U`:
`(hooiStepMatrix k T U) * (hooiStepMatrix k T U)ᵀ =
(modeUnfold k T) * (⨂_{j ≠ k} (U_j U_jᵀ)) * (modeUnfold k T)ᵀ`. -/
theorem hooiStepMatrix_mul_transpose {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    (hooiStepMatrix k T U) * (hooiStepMatrix k T U)ᵀ =
      modeUnfold k T * modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ U j.1 * (U j.1)ᵀ) *
        (modeUnfold k T)ᵀ := by
  rw [hooiStepMatrix_def, Matrix.transpose_mul, modeKronOp_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (modeKronOp _), modeKronOp_mul, ← Matrix.mul_assoc]

/-- When `s k = n k` and `U k` is the casted identity matrix, `hooiStepMatrix k T U` coincides
with the mode-`k` unfolding of `multilinearContract (fun j ↦ (U j)ᵀ) T` up to `Fin.cast`. -/
theorem hooiStepMatrix_eq_modeUnfold_multilinearContract {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) (hsk : s k = n k)
    (hUk : U k = (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ).submatrix id (Fin.cast hsk)) :
    (hooiStepMatrix k T U).submatrix (Fin.cast hsk) id =
      modeUnfold k (multilinearContract (fun j ↦ (U j)ᵀ) T) := by
  rw [← transpose_mul_hooiStepMatrix, hUk]
  ext i rest
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Mode-`k` HOOI update factor: a top-`min (r k) (n k)` left singular basis of
`hooiStepMatrix k T U`. -/
noncomputable def hooiStepFactor {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  (exists_isTopLeftSingularBasis (hooiStepMatrix k T U)
    (by simpa only [Fintype.card_fin] using Nat.min_le_right (r k) (n k))).choose

/-- Definitional expansion of `Matrix.hooiStepFactor`. -/
theorem hooiStepFactor_def {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    hooiStepFactor k T r U =
      (exists_isTopLeftSingularBasis (hooiStepMatrix k T U)
        (by simpa only [Fintype.card_fin] using Nat.min_le_right (r k) (n k))).choose := by rfl

/-- `Matrix.hooiStepFactor k T r U` is a top-`min (r k) (n k)` left singular basis of
`Matrix.hooiStepMatrix k T U`. -/
theorem isTopLeftSingularBasis_hooiStepFactor {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    (hooiStepMatrix k T U).IsTopLeftSingularBasis (min (r k) (n k))
      (hooiStepFactor k T r U) := by
  rw [hooiStepFactor_def]
  exact (exists_isTopLeftSingularBasis (hooiStepMatrix k T U)
    (by simpa only [Fintype.card_fin] using Nat.min_le_right (r k) (n k))).choose_spec

/-- `Matrix.hooiStepFactor k T r U` has orthonormal columns. -/
theorem isOrthonormalCols_hooiStepFactor {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ) :
    (hooiStepFactor k T r U).IsOrthonormalCols :=
  (isTopLeftSingularBasis_hooiStepFactor k T r U).1

/-- `Matrix.hooiStepFactor k T r U` depends only on the mode factors `U j` for `j ≠ k`. -/
theorem hooiStepFactor_congr {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    {U V : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ}
    (hUV : ∀ j : Fin d, j ≠ k → U j = V j) :
    hooiStepFactor k T r U = hooiStepFactor k T r V := by
  simp only [hooiStepFactor_def, hooiStepMatrix_congr k T hUV]

/-- Updating mode `k` of `U` leaves `Matrix.hooiStepFactor k T r U` unchanged. -/
@[simp] theorem hooiStepFactor_update_self {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {s : Fin d → ℕ}
    (U : (j : Fin d) → Matrix (Fin (n j)) (Fin (s j)) ℝ)
    (M : Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    hooiStepFactor k T r (Function.update U k M) = hooiStepFactor k T r U :=
  hooiStepFactor_congr k T r fun _ hj ↦ Function.update_of_ne hj M U

/-- Sequential Gauss--Seidel prefix update after updating the first `m` modes `0, …, m - 1` of
`U`. -/
noncomputable def hooiPrefixStep {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    ℕ → (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  Nat.rec U fun m prev ↦
    if h : m < d then Function.update prev ⟨m, h⟩ (hooiStepFactor ⟨m, h⟩ T r prev) else prev

/-- Definitional expansion of `Matrix.hooiPrefixStep`. -/
theorem hooiPrefixStep_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    hooiPrefixStep T r U = Nat.rec U (fun m prev ↦
      if h : m < d then Function.update prev ⟨m, h⟩ (hooiStepFactor ⟨m, h⟩ T r prev)
      else prev) := by
  rfl

@[simp] theorem hooiPrefixStep_zero {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    hooiPrefixStep T r U 0 = U := by rfl

@[simp] theorem hooiPrefixStep_succ {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (m : ℕ) :
    hooiPrefixStep T r U (m + 1) =
      if h : m < d then
        Function.update (hooiPrefixStep T r U m) ⟨m, h⟩
          (hooiStepFactor ⟨m, h⟩ T r (hooiPrefixStep T r U m))
      else hooiPrefixStep T r U m := by rfl

/-- Evaluation of `Matrix.hooiPrefixStep` at step `m + 1` when `m < d`. -/
theorem hooiPrefixStep_succ_of_lt {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) {m : ℕ} (hm : m < d) :
    hooiPrefixStep T r U (m + 1) =
      Function.update (hooiPrefixStep T r U m) ⟨m, hm⟩
        (hooiStepFactor ⟨m, hm⟩ T r (hooiPrefixStep T r U m)) := by
  simp only [hooiPrefixStep_succ, hm, ↓reduceDIte]

/-- Stabilization of `Matrix.hooiPrefixStep` for `d ≤ m`. -/
theorem hooiPrefixStep_succ_of_ge {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) {m : ℕ} (hm : d ≤ m) :
    hooiPrefixStep T r U (m + 1) = hooiPrefixStep T r U m := by
  simp only [hooiPrefixStep_succ, Nat.not_lt_of_ge hm, ↓reduceDIte]

/-- Unupdated modes `m ≤ k` keep their initial factors in `Matrix.hooiPrefixStep`. -/
theorem hooiPrefixStep_apply_of_le {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ)
    {m : ℕ} {k : Fin d} (hm : m ≤ k.1) :
    hooiPrefixStep T r U m k = U k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hooiPrefixStep_succ]
    split_ifs with hlt
    · rw [Function.update_of_ne (fun h ↦ by
        have hk : k.1 = m := by simpa using congrArg Fin.val h
        omega)]
      exact ih (by omega)
    · exact ih (by omega)

/-- Updated modes `k < m` stabilize at step `k + 1` in `Matrix.hooiPrefixStep`. -/
theorem hooiPrefixStep_apply_of_lt {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ)
    {m : ℕ} {k : Fin d} (hk : k.1 < m) :
    hooiPrefixStep T r U m k = hooiPrefixStep T r U (k.1 + 1) k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · rfl
    · rw [hooiPrefixStep_succ]
      split_ifs with hmd
      · rw [Function.update_of_ne (fun h ↦ by
          have hk' : k.1 = m := by simpa using congrArg Fin.val h
          omega)]
        exact ih hlt
      · exact ih hlt

/-- Value of mode `k` immediately after its update in `Matrix.hooiPrefixStep`. -/
theorem hooiPrefixStep_apply_succ_self {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (k : Fin d) :
    hooiPrefixStep T r U (k.1 + 1) k = hooiStepFactor k T r (hooiPrefixStep T r U k.1) := by
  rw [hooiPrefixStep_succ_of_lt T r U k.2]
  rw [show (⟨k.1, k.2⟩ : Fin d) = k from Fin.ext rfl, Function.update_self]

/-- Any updated mode `k < m` in `Matrix.hooiPrefixStep` has orthonormal columns. -/
theorem isOrthonormalCols_hooiPrefixStep_of_lt {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ)
    {m : ℕ} {k : Fin d} (hk : k.1 < m) :
    (hooiPrefixStep T r U m k).IsOrthonormalCols := by
  rw [hooiPrefixStep_apply_of_lt T r U hk, hooiPrefixStep_apply_succ_self]
  exact isOrthonormalCols_hooiStepFactor k T r _

/-- All modes of `Matrix.hooiPrefixStep` have orthonormal columns whenever `U` does. -/
theorem isOrthonormalCols_hooiPrefixStep {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) (m : ℕ) (k : Fin d) :
    (hooiPrefixStep T r U m k).IsOrthonormalCols := by
  rcases lt_or_ge k.1 m with hlt | hge
  · exact isOrthonormalCols_hooiPrefixStep_of_lt T r U hlt
  · rw [hooiPrefixStep_apply_of_le T r U hge]; exact hU k

/-- One full sequential Gauss--Seidel HOOI sweep over modes `0, …, d - 1`. -/
noncomputable def hooiSweep {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  hooiPrefixStep T r U d

/-- Definitional expansion of `Matrix.hooiSweep`. -/
theorem hooiSweep_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    hooiSweep T r U = hooiPrefixStep T r U d := by rfl

/-- Exact sequential Gauss--Seidel sweep formula:
`hooiSweep T r U k = hooiStepFactor k T r (fun j ↦ if j < k then hooiSweep T r U j else U j)`. -/
theorem hooiSweep_apply {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (k : Fin d) :
    hooiSweep T r U k =
      hooiStepFactor k T r (fun j ↦ if j < k then hooiSweep T r U j else U j) := by
  rw [hooiSweep_def, hooiPrefixStep_apply_of_lt T r U k.2, hooiPrefixStep_apply_succ_self]
  refine hooiStepFactor_congr k T r fun j _ ↦ ?_
  by_cases hlt : j < k
  · simp only [hlt, ↓reduceIte, hooiPrefixStep_apply_of_lt T r U hlt,
      hooiPrefixStep_apply_of_lt T r U j.2]
  · simp only [hlt, ↓reduceIte]
    rw [hooiPrefixStep_apply_of_le T r U (Nat.le_of_not_lt fun h ↦ hlt (Fin.lt_def.mpr h))]

/-- Every mode factor produced by `Matrix.hooiSweep` has orthonormal columns. -/
theorem isOrthonormalCols_hooiSweep {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (k : Fin d) :
    (hooiSweep T r U k).IsOrthonormalCols :=
  isOrthonormalCols_hooiPrefixStep_of_lt T r U k.2

/-- Iterated HOOI sequence starting from an initial factor family `U₀`. -/
noncomputable def hooiIter {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    ℕ → (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  Nat.rec U₀ fun _ prev ↦ hooiSweep T r prev

/-- Definitional expansion of `Matrix.hooiIter`. -/
theorem hooiIter_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    hooiIter T r U₀ = Nat.rec U₀ (fun _ prev ↦ hooiSweep T r prev) := by rfl

@[simp] theorem hooiIter_zero {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
    hooiIter T r U₀ 0 = U₀ := by rfl

@[simp] theorem hooiIter_succ {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (t : ℕ) :
    hooiIter T r U₀ (t + 1) = hooiSweep T r (hooiIter T r U₀ t) := by rfl

/-- Exact sequential Gauss--Seidel sweep equation for `Matrix.hooiIter`:
`(hooiIter T r U₀ (t + 1)) k = hooiStepFactor k T r
(fun j ↦ if j < k then hooiIter T r U₀ (t + 1) j else hooiIter T r U₀ t j)`. -/
theorem hooiIter_succ_apply {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (t : ℕ) (k : Fin d) :
    hooiIter T r U₀ (t + 1) k =
      hooiStepFactor k T r
        (fun j ↦ if j < k then hooiIter T r U₀ (t + 1) j else hooiIter T r U₀ t j) := by
  rw [hooiIter_succ, hooiSweep_apply]

/-- Every iterate `t + 1` of `Matrix.hooiIter` has orthonormal columns. -/
theorem isOrthonormalCols_hooiIter_succ {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (t : ℕ) (k : Fin d) :
    (hooiIter T r U₀ (t + 1) k).IsOrthonormalCols :=
  isOrthonormalCols_hooiSweep T r (hooiIter T r U₀ t) k

/-- All iterates of `Matrix.hooiIter` have orthonormal columns whenever `U₀` does. -/
theorem isOrthonormalCols_hooiIter {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    {U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ}
    (hU₀ : ∀ k : Fin d, (U₀ k).IsOrthonormalCols) (t : ℕ) (k : Fin d) :
    (hooiIter T r U₀ t k).IsOrthonormalCols := by
  cases t with
  | zero => exact hU₀ k
  | succ t => exact isOrthonormalCols_hooiIter_succ T r U₀ t k

/-- HOOI initialized via diagonal deletion (`Matrix.diagDeletionFactors`). -/
noncomputable def hooiFactors {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (t : ℕ) :
    (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  hooiIter T r (diagDeletionFactors T r) t

/-- Definitional expansion of `Matrix.hooiFactors`. -/
theorem hooiFactors_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (t : ℕ) :
    hooiFactors T r t = hooiIter T r (diagDeletionFactors T r) t := by rfl

@[simp] theorem hooiFactors_zero {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) :
    hooiFactors T r 0 = diagDeletionFactors T r := by rfl

@[simp] theorem hooiFactors_succ {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (t : ℕ) :
    hooiFactors T r (t + 1) = hooiSweep T r (hooiFactors T r t) := by rfl

/-- Exact sequential Gauss--Seidel sweep equation for `Matrix.hooiFactors`. -/
theorem hooiFactors_succ_apply {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (t : ℕ) (k : Fin d) :
    hooiFactors T r (t + 1) k =
      hooiStepFactor k T r
        (fun j ↦ if j < k then hooiFactors T r (t + 1) j else hooiFactors T r t j) :=
  hooiIter_succ_apply T r (diagDeletionFactors T r) t k

/-- Every factor produced by `Matrix.hooiFactors` has orthonormal columns for all `t : ℕ`. -/
theorem isOrthonormalCols_hooiFactors {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) (t : ℕ) (k : Fin d) :
    (hooiFactors T r t k).IsOrthonormalCols :=
  isOrthonormalCols_hooiIter T r (isOrthonormalCols_diagDeletionFactors T r) t k

open scoped Matrix.Norms.Frobenius in
/-- **Dual Eckart--Young projection maximality**: a top-`r` left singular basis `Z` of `A`
maximizes `‖Qᵀ * A‖_F` among all orthonormal-column matrices `Q : Matrix m (Fin r) ℝ`. -/
theorem IsTopLeftSingularBasis.le_frobenius_norm_transpose_mul {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {r : ℕ}
    {Z Q : Matrix m (Fin r) ℝ} (hZ : A.IsTopLeftSingularBasis r Z)
    (hQ : Q.IsOrthonormalCols) :
    ‖Qᵀ * A‖ ≤ ‖Zᵀ * A‖ := by
  have hsq : ‖Qᵀ * A‖ ^ 2 ≤ ‖Zᵀ * A‖ ^ 2 := by
    have hZeq := sq_frobenius_norm_one_sub_proj_mul_add_transpose_mul hZ.1 A
    have hQeq := sq_frobenius_norm_one_sub_proj_mul_add_transpose_mul hQ A
    linarith [hZ.le_frobenius_norm_one_sub_proj_mul_sq hQ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- Single-mode HOOI step core-norm ascent at the matrix level: if `(U k).IsOrthonormalCols`, then
`‖(U k)ᵀ * hooiStepMatrix k T U‖_F ≤ ‖(hooiStepFactor k T r U)ᵀ * hooiStepMatrix k T U‖_F`. -/
theorem frobenius_norm_transpose_hooiStepFactor_mul_ge {d : ℕ} {n r : Fin d → ℕ} (k : Fin d)
    (T : ((j : Fin d) → Fin (n j)) → ℝ)
    {U : (j : Fin d) → Matrix (Fin (n j)) (Fin (min (r j) (n j))) ℝ}
    (hUk : (U k).IsOrthonormalCols) :
    ‖(U k)ᵀ * hooiStepMatrix k T U‖ ≤ ‖(hooiStepFactor k T r U)ᵀ * hooiStepMatrix k T U‖ :=
  (isTopLeftSingularBasis_hooiStepFactor k T r U).le_frobenius_norm_transpose_mul hUk

open scoped Matrix.Norms.Frobenius in
/-- Updating mode `k` via `hooiStepFactor k T r U` does not decrease the Frobenius norm of the
contracted core tensor whenever `(U k).IsOrthonormalCols`. -/
theorem hooiPrefixStep_succ_core_frobeniusNorm_mono {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) (m : ℕ) :
    frobeniusNorm (multilinearContract (fun k ↦ (hooiPrefixStep T r U m k)ᵀ) T) ≤
      frobeniusNorm (multilinearContract (fun k ↦ (hooiPrefixStep T r U (m + 1) k)ᵀ) T) := by
  rw [hooiPrefixStep_succ]
  split_ifs with hm
  · set k : Fin d := ⟨m, hm⟩
    have hnorm₁ :
        frobeniusNorm (multilinearContract (fun j ↦ (hooiPrefixStep T r U m j)ᵀ) T) =
          ‖(hooiPrefixStep T r U m k)ᵀ * hooiStepMatrix k T (hooiPrefixStep T r U m)‖ := by
      rw [← frobenius_norm_modeUnfold_eq k, ← transpose_mul_hooiStepMatrix]
    have hnorm₂ :
        frobeniusNorm
            (multilinearContract
              (fun j ↦ (Function.update (hooiPrefixStep T r U m) k
                (hooiStepFactor k T r (hooiPrefixStep T r U m)) j)ᵀ) T) =
          ‖(hooiStepFactor k T r (hooiPrefixStep T r U m))ᵀ *
            hooiStepMatrix k T (hooiPrefixStep T r U m)‖ := by
      rw [← frobenius_norm_modeUnfold_eq k, ← transpose_mul_hooiStepMatrix,
        Function.update_self, hooiStepMatrix_update_self]
    rw [hnorm₁, hnorm₂]
    exact frobenius_norm_transpose_hooiStepFactor_mul_ge k T
      (isOrthonormalCols_hooiPrefixStep T r hU m k)
  · exact le_rfl

/-- Prefix monotone ascent of the core Frobenius norm during `Matrix.hooiPrefixStep`. -/
theorem hooiPrefixStep_core_frobeniusNorm_mono {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    frobeniusNorm (multilinearContract (fun k ↦ (hooiPrefixStep T r U m₁ k)ᵀ) T) ≤
      frobeniusNorm (multilinearContract (fun k ↦ (hooiPrefixStep T r U m₂ k)ᵀ) T) := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hooiPrefixStep_succ_core_frobeniusNorm_mono T r hU _)

/-- **Single-sweep core-norm ascent**: one HOOI sweep does not decrease the core Frobenius norm
whenever `U` has orthonormal columns. -/
theorem hooiSweep_core_frobeniusNorm_mono {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) :
    frobeniusNorm (multilinearContract (fun k ↦ (U k)ᵀ) T) ≤
      frobeniusNorm (multilinearContract (fun k ↦ (hooiSweep T r U k)ᵀ) T) := by
  simpa only [hooiSweep_def, hooiPrefixStep_zero] using
    hooiPrefixStep_core_frobeniusNorm_mono T r hU (Nat.zero_le d)

/-- **HOOI core-norm ascent**: each iteration `t ↦ t + 1` of `Matrix.hooiIter` does not decrease
the core Frobenius norm whenever `U₀` has orthonormal columns or `1 ≤ t`. -/
theorem hooi_core_frobeniusNorm_mono {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ)
    (U₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) (t : ℕ)
    (ht : (∀ k : Fin d, (U₀ k).IsOrthonormalCols) ∨ 1 ≤ t) :
    frobeniusNorm (multilinearContract (fun k ↦ (hooiIter T r U₀ t k)ᵀ) T) ≤
      frobeniusNorm (multilinearContract (fun k ↦ (hooiIter T r U₀ (t + 1) k)ᵀ) T) := by
  have horth : ∀ k : Fin d, (hooiIter T r U₀ t k).IsOrthonormalCols := by
    rcases ht with hU₀ | ht1
    · exact isOrthonormalCols_hooiIter T r hU₀ t
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
      exact isOrthonormalCols_hooiIter_succ T r U₀ t'
  rw [hooiIter_succ]
  exact hooiSweep_core_frobeniusNorm_mono T r horth

/-- **Monotone core-norm ascent for diagonal-deletion HOOI**: for all `t₁ ≤ t₂`,
`‖core(t₁)‖_F ≤ ‖core(t₂)‖_F`. -/
theorem hooiFactors_core_frobeniusNorm_mono {d : ℕ} {n : Fin d → ℕ}
    (T : ((j : Fin d) → Fin (n j)) → ℝ) (r : Fin d → ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r t₁ k)ᵀ) T) ≤
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r t₂ k)ᵀ) T) := by
  induction ht with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    simpa only [hooiFactors_def] using
      hooi_core_frobeniusNorm_mono T r (diagDeletionFactors T r) _
        (Or.inl (isOrthonormalCols_diagDeletionFactors T r))

end HOOI

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- **One-step exact HOOI recovery witness on `Fin 3`**: on the rank-1 tensor
`T = u ⊗ u ⊗ u` with `u = [2, 1]ᵀ` and `r = (1, 1, 1)`, diagonal-deletion initialization yields
a strictly suboptimal core norm `‖core(0)‖_F = √(729 / 8) < ‖core(1)‖_F`, while a single
sequential HOOI sweep attains exact full energy `‖core(1)‖_F = ‖T‖_F = 5 √5`. -/
theorem hooiFactors_one_step_exact_fin_three_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let r : Fin 3 → ℕ := fun _ ↦ 1
    let u : Fin 2 → ℝ := ![2, 1]
    let T : ((k : Fin 3) → Fin (n k)) → ℝ := fun θ ↦ ∏ k : Fin 3, u (θ k)
    frobeniusNorm T = 5 * Real.sqrt 5 ∧
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 0 k)ᵀ) T) =
        Real.sqrt (729 / 8) ∧
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 0 k)ᵀ) T) <
        frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 1 k)ᵀ) T) ∧
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 1 k)ᵀ) T) =
        frobeniusNorm T := by
  intro n r u T
  have hT_sq : frobeniusNorm T ^ 2 = 125 := by
    rw [sq_frobeniusNorm, frobeniusInner_def]
    have hsum : ∑ θ : Fin 3 → Fin 2, T θ * T θ =
        ∑ θ : Fin 3 → Fin 2, ∏ k : Fin 3, (u (θ k) ^ 2) :=
      Finset.sum_congr rfl fun θ _ ↦ by
        dsimp only [T]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ (sq (u (θ k))).symm
    change ∑ θ : Fin 3 → Fin 2, T θ * T θ = 125
    rw [hsum, ← Fintype.prod_sum (fun (_ : Fin 3) (i : Fin 2) ↦ u i ^ 2)]
    simp only [u, Fin.sum_univ_two, Fin.prod_univ_three]
    norm_num
  have hT_norm : frobeniusNorm T = 5 * Real.sqrt 5 := by
    refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp ?_
    rw [hT_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 50
  have hG_eq (k : Fin 3) : diagDeletionGram k T = G := by
    ext i j
    rw [diagDeletionGram_apply, hollow_apply]
    split_ifs with hij
    · simp [G, hij]
    · rw [Matrix.mul_apply]
      have hsplit (a : Fin 2) (rest : {m : Fin 3 // m ≠ k} → Fin 2) :
          modeUnfold k T a rest = u a * ∏ m : {m : Fin 3 // m ≠ k}, u (rest m) := by
        rw [modeUnfold_apply]
        dsimp only [T]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceDIte]
        congr 1
        rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun m ↦ m ≠ k)
          (fun _ ↦ by simp)]
        exact Finset.prod_congr rfl fun m _ ↦ by simp only [m.2, ↓reduceDIte]
      have hsum_rest :
          (∑ rest : {m : Fin 3 // m ≠ k} → Fin 2,
              modeUnfold k T i rest * (modeUnfold k T)ᵀ rest j) =
            (u i * u j) *
              ∑ rest : {m : Fin 3 // m ≠ k} → Fin 2,
                ∏ m : {m : Fin 3 // m ≠ k}, u (rest m) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Matrix.transpose_apply, hsplit i rest, hsplit j rest]
        calc (u i * ∏ m : {m : Fin 3 // m ≠ k}, u (rest m)) *
              (u j * ∏ m : {m : Fin 3 // m ≠ k}, u (rest m))
            = (u i * u j) * ((∏ m : {m : Fin 3 // m ≠ k}, u (rest m)) *
                (∏ m : {m : Fin 3 // m ≠ k}, u (rest m))) := by ring
          _ = (u i * u j) * ∏ m : {m : Fin 3 // m ≠ k}, u (rest m) ^ 2 := by
              rw [← Finset.prod_mul_distrib]
              congr 1; exact Finset.prod_congr rfl fun m _ ↦ (sq (u (rest m))).symm
      have hprod_sum :
          (∑ rest : {m : Fin 3 // m ≠ k} → Fin 2,
              ∏ m : {m : Fin 3 // m ≠ k}, u (rest m) ^ 2) = 25 := by
        rw [← Fintype.prod_sum (fun (_ : {m : Fin 3 // m ≠ k}) (a : Fin 2) ↦ u a ^ 2)]
        have hfive : ∀ _ : {m : Fin 3 // m ≠ k}, (∑ a : Fin 2, u a ^ 2) = 5 := fun _ ↦ by
          simp only [u, Fin.sum_univ_two]; norm_num
        simp_rw [Finset.prod_congr rfl fun m _ ↦ hfive m, Finset.prod_const, Finset.card_univ]
        have hcard : Fintype.card {m : Fin 3 // m ≠ k} = 2 := by
          fin_cases k <;> decide
        rw [hcard]; norm_num
      have hij_prod : u i * u j = 2 := by
        fin_cases i <;> fin_cases j <;> simp_all [u]
      rw [hsum_rest, hprod_sum, hij_prod]
      simp only [G, Matrix.of_apply, hij, ↓reduceIte]
      norm_num
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_eig0 : hG_herm.eigenvalues₀ 0 = 50 := by
    let bFun : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if k = 0 ∨ i = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
    have hb_orth : Orthonormal ℝ bFun := by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [bFun, EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two]
    let b2 : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      OrthonormalBasis.mk hb_orth (hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank
        (by simp [finrank_euclideanSpace])).ge
    have hb2_apply (k : Fin 2) : b2 k = bFun k := by
      simp [b2, OrthonormalBasis.coe_mk]
    let idx2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
    let b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      b2.reindex idx2.symm
    let μ2 : Fin 2 → ℝ := fun k ↦ if k = 0 then 50 else -50
    have hb2_eig (k : Fin 2) : G.toEuclideanLin (b2 k) = (μ2 k) • b2 k := by
      rw [hb2_apply]; ext j
      fin_cases k <;> fin_cases j <;>
        simp [bFun, μ2, G, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ μ2 (idx2 k)
    have hb_eig (k : Fin (Fintype.card (Fin 2))) : G.toEuclideanLin (b k) = (μ k) • b k := by
      simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, μ] using hb2_eig (idx2 k)
    have hanti2 : Antitone μ2 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [μ2]
    have hanti : Antitone μ := fun i j hij ↦ hanti2 (show idx2 i ≤ idx2 j from hij)
    have hfun := (isSymmetric_toEuclideanLin_iff.mpr hG_herm).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace b hanti hb_eig
    have heq := congrFun hfun 0
    have h0eq : (isSymmetric_toEuclideanLin_iff.mpr hG_herm).eigenvalues finrank_euclideanSpace 0 =
        hG_herm.eigenvalues₀ 0 := by rfl
    rw [← h0eq, heq]
    simp [μ, μ2, idx2]
  let idx0 : Fin (min (r 0) (n 0)) := ⟨0, by decide⟩
  have hdot_init (k : Fin 3) :
      (∑ i : Fin 2, u i * hooiFactors T r 0 k i ⟨0, by simp [r, n]⟩) ^ 2 = 9 / 2 := by
    let U0k : Matrix (Fin 2) (Fin 1) ℝ :=
      (hooiFactors T r 0 k).submatrix id (Fin.cast (by simp [r, n]))
    have htop0 : IsTopEigenvectorBasis (diagDeletionGram k T) (min (r k) (n k))
        (hooiFactors T r 0 k) := by
      simpa only [hooiFactors_zero, diagDeletionFactors_apply] using
        isTopEigenvectorBasis_diagDeletionFactor T r k
    have htop : IsTopEigenvectorBasis (diagDeletionGram k T) 1 U0k :=
      htop0.submatrix_cast (by simp [r, n])
    have hGG : (diagDeletionGram k T).IsHermitian := isHermitian_diagDeletionGram k T
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
      (congrArg Matrix.toEuclideanLin (hG_eq k))
      (isSymmetric_toEuclideanLin_iff.mpr hGG) (isSymmetric_toEuclideanLin_iff.mpr hG_herm)
      finrank_euclideanSpace
    have hlam0 : hGG.eigenvalues₀ 0 = 50 := by
      change (isSymmetric_toEuclideanLin_iff.mpr hGG).eigenvalues finrank_euclideanSpace 0 = 50
      exact (congrFun hcongr 0).trans hG_eig0
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 2) := U0k.toEuclideanLin v
    have hx_norm : ‖x‖ = 1 := by
      rw [show x = U0k.toEuclideanLin v from rfl, htop.isOrthonormalCols.norm_toEuclideanLin]
      simp [v]
    have hray := htop.rayleigh_lower hGG (by omega) (by decide) ⟨v, rfl⟩
    rw [show (⟨1 - 1, by simp⟩ : Fin (Fintype.card (Fin 2))) = 0 from by simp, hlam0, hx_norm,
      one_pow, mul_one] at hray
    have hx_coord (i : Fin 2) : x.ofLp i = U0k i 0 := by
      simp [x, v, Matrix.toLpLin_apply]
    have hquad : ⟪x, (diagDeletionGram k T).toEuclideanLin x⟫_ℝ =
        100 * U0k 0 0 * U0k 1 0 := by
      rw [hG_eq k, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, hx_coord, toLpLin_apply, mulVec, dotProduct, of_apply, ite_mul,
        zero_mul, RCLike.inner_apply, conj_trivial, G]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    have hunit : U0k 0 0 ^ 2 + U0k 1 0 ^ 2 = 1 := by
      have h00 := congrFun (congrFun (isOrthonormalCols_iff.mp htop.isOrthonormalCols) 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h00
      simpa only [Matrix.transpose_apply, ← sq] using h00
    have hsq_diff : (U0k 0 0 - U0k 1 0) ^ 2 ≤ 0 := by linarith
    have heq_entries : U0k 0 0 = U0k 1 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq_diff (sq_nonneg _)))
    have ha_sq : U0k 0 0 ^ 2 = 1 / 2 := by nlinarith
    have hsum_eq : ∑ i : Fin 2, u i * U0k i 0 = 3 * U0k 0 0 := by
      simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, heq_entries]
      ring
    have hU0k_eq (i : Fin 2) : hooiFactors T r 0 k i ⟨0, by simp [r, n]⟩ = U0k i 0 := rfl
    simp_rw [hU0k_eq, hsum_eq]
    nlinarith
  have hcore_sq (V : (k : Fin 3) → Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ) :
      frobeniusNorm (multilinearContract (fun k ↦ (V k)ᵀ) T) ^ 2 =
        ∏ k : Fin 3, (∑ i : Fin 2, u i * V k i ⟨0, by simp [r, n]⟩) ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_def]
    let z0 : (k : Fin 3) → Fin (min (r k) (n k)) := fun k ↦ ⟨0, by simp [r, n]⟩
    have hcard : (Finset.univ : Finset ((k : Fin 3) → Fin (min (r k) (n k)))) = {z0} := by
      ext θ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext k; exact Fin.ext (by
        have hlt : ((θ k : Fin _) : ℕ) < 1 := (θ k).2
        dsimp only [z0]
        omega)
    rw [hcard, Finset.sum_singleton]
    have hval : multilinearContract (fun k ↦ (V k)ᵀ) T z0 =
        ∏ k : Fin 3, (∑ i : Fin 2, u i * V k i ⟨0, by simp [r, n]⟩) := by
      rw [multilinearContract_apply]
      have hterm (θ : (k : Fin 3) → Fin (n k)) :
          (∏ k : Fin 3, (V k)ᵀ (z0 k) (θ k)) * T θ =
            ∏ k : Fin 3, (u (θ k) * V k (θ k) ⟨0, by simp [r, n]⟩) := by
        dsimp only [T, z0]
        rw [mul_comm, ← Finset.prod_mul_distrib]
        rfl
      have hterm' :
          (∑ θ : (k : Fin 3) → Fin (n k), (∏ k : Fin 3, (V k)ᵀ (z0 k) (θ k)) * T θ) =
            ∑ θ : (k : Fin 3) → Fin (n k),
              ∏ k : Fin 3, (u (θ k) * V k (θ k) ⟨0, by simp [r, n]⟩) :=
        Finset.sum_congr rfl fun θ _ ↦ hterm θ
      rw [hterm', ← Fintype.prod_sum
        (fun (k : Fin 3) (i : Fin 2) ↦ u i * V k i ⟨0, by simp [r, n]⟩)]
    rw [hval, ← sq, Finset.prod_pow]
  have hstep_exact (k : Fin 3)
      (V : (j : Fin 3) → Matrix (Fin (n j)) (Fin (min (r j) (n j))) ℝ)
      (hV : ∀ j : Fin 3, j ≠ k → ∑ i : Fin 2, u i * V j i ⟨0, by simp [r, n]⟩ ≠ 0) :
      (∑ i : Fin 2, u i * hooiStepFactor k T r V i ⟨0, by simp [r, n]⟩) ^ 2 = 5 := by
    let A := hooiStepMatrix k T V
    let Z := hooiStepFactor k T r V
    let zRest : (j : {j : Fin 3 // j ≠ k}) → Fin (min (r j.1) (n j.1)) :=
      fun _ ↦ ⟨0, by simp [r, n]⟩
    let c : ℝ := ∏ m : {j : Fin 3 // j ≠ k}, (∑ a : Fin 2, u a * V m.1 a ⟨0, by simp [r, n]⟩)
    have hc_ne : c ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ hV m.1 m.2
    have hA_apply (i : Fin 2) (rest : (j : {j : Fin 3 // j ≠ k}) → Fin (min (r j.1) (n j.1))) :
        A i rest = u i * c := by
      change (modeUnfold k T * modeKronOp (fun j : {j : Fin 3 // j ≠ k} ↦ V j.1)) i rest =
        u i * c
      rw [Matrix.mul_apply]
      have hsplit (rest' : {j : Fin 3 // j ≠ k} → Fin 2) :
          modeUnfold k T i rest' = u i * ∏ m : {j : Fin 3 // j ≠ k}, u (rest' m) := by
        rw [modeUnfold_apply]; dsimp only [T]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceDIte]; congr 1
        rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun m ↦ m ≠ k)
          (fun _ ↦ by simp)]
        exact Finset.prod_congr rfl fun m _ ↦ by simp only [m.2, ↓reduceDIte]
      have hrest0 : rest = zRest := funext fun m ↦ Fin.ext (by
        have hlt : ((rest m : Fin _) : ℕ) < 1 := (rest m).2
        dsimp only [zRest]
        omega)
      have hsum_eq :
          (∑ rest' : {j : Fin 3 // j ≠ k} → Fin 2,
              modeUnfold k T i rest' * modeKronOp (fun j : {j : Fin 3 // j ≠ k} ↦ V j.1)
                rest' rest) =
            u i * ∑ rest' : {j : Fin 3 // j ≠ k} → Fin 2,
              ∏ m : {j : Fin 3 // j ≠ k}, u (rest' m) * V m.1 (rest' m) ⟨0, by simp [r, n]⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rest' _ ↦ ?_
        rw [hsplit rest', modeKronOp_apply, mul_assoc]
        congr 1; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ by rw [hrest0]
      rw [hsum_eq, ← Fintype.prod_sum
        (fun (m : {j : Fin 3 // j ≠ k}) (a : Fin 2) ↦ u a * V m.1 a ⟨0, by simp [r, n]⟩)]
    have hA_norm_sq : ‖A‖ ^ 2 = 5 * c ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hcard :
          (Finset.univ : Finset ((j : {j : Fin 3 // j ≠ k}) → Fin (min (r j.1) (n j.1)))) =
            {zRest} := by
        ext θ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext m; exact Fin.ext (by
          have hlt : ((θ m : Fin _) : ℕ) < 1 := (θ m).2
          dsimp only [zRest]
          omega)
      simp_rw [hcard, Finset.sum_singleton, hA_apply]
      dsimp only [n]
      rw [Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hW_norm_sq (W : Matrix (Fin 2) (Fin (min (r k) (n k))) ℝ) :
        ‖Wᵀ * A‖ ^ 2 = (∑ i : Fin 2, u i * W i ⟨0, by simp [r, n]⟩) ^ 2 * c ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hcard :
          (Finset.univ : Finset ((j : {j : Fin 3 // j ≠ k}) → Fin (min (r j.1) (n j.1)))) =
            {zRest} := by
        ext θ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext m; exact Fin.ext (by
          have hlt : ((θ m : Fin _) : ℕ) < 1 := (θ m).2
          dsimp only [zRest]
          omega)
      let j0 : Fin (min (r k) (n k)) := ⟨0, by simp [r, n]⟩
      have hcard1 : (Finset.univ : Finset (Fin (min (r k) (n k)))) = {j0} := by
        ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by
          have hlt : (a : ℕ) < 1 := a.2
          dsimp only [j0]
          omega)
      simp_rw [hcard1, hcard, Finset.sum_singleton]
      have h00 : (Wᵀ * A) j0 zRest = (∑ i : Fin 2, u i * W i j0) * c := by
        rw [Matrix.mul_apply]
        calc ∑ i : Fin 2, Wᵀ j0 i * A i zRest
            = ∑ i : Fin 2, (u i * W i j0) * c := Finset.sum_congr rfl fun i _ ↦ by
                rw [Matrix.transpose_apply, hA_apply]; ring
          _ = (∑ i : Fin 2, u i * W i j0) * c := (Finset.sum_mul _ _ _).symm
      rw [h00, mul_pow]
    let Q : Matrix (Fin 2) (Fin (min (r k) (n k))) ℝ := Matrix.of fun i _ ↦ u i / Real.sqrt 5
    have hQ_orth : Q.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]; ext i j
      have hi0 : i = ⟨0, by simp [r, n]⟩ := Fin.ext (by have := i.2; simp [r, n] at this; omega)
      have hj0 : j = ⟨0, by simp [r, n]⟩ := Fin.ext (by have := j.2; simp [r, n] at this; omega)
      subst hi0 hj0
      simp only [Q, u, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hQ_dot : (∑ i : Fin 2, u i * Q i ⟨0, by simp [r, n]⟩) ^ 2 = 5 := by
      have hsum : ∑ i : Fin 2, u i * Q i ⟨0, by simp [r, n]⟩ = Real.sqrt 5 := by
        simp only [Q, u, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc 2 * (2 / Real.sqrt 5) + 1 * (1 / Real.sqrt 5) = 5 / Real.sqrt 5 := by ring
          _ = Real.sqrt 5 := by
              rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
                Real.mul_self_sqrt (by norm_num)]
      rw [hsum, Real.sq_sqrt (by norm_num)]
    have hQ_le : ‖Qᵀ * A‖ ^ 2 ≤ ‖Zᵀ * A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((isTopLeftSingularBasis_hooiStepFactor k T r V).le_frobenius_norm_transpose_mul hQ_orth) 2
    have hZ_le : ‖Zᵀ * A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      have hsq := sq_frobenius_norm_one_sub_proj_mul_add_transpose_mul
        (isOrthonormalCols_hooiStepFactor k T r V) A
      linarith [sq_nonneg ‖(1 - Z * Zᵀ) * A‖]
    have hQ_eq : ‖Qᵀ * A‖ ^ 2 = 5 * c ^ 2 := by rw [hW_norm_sq Q, hQ_dot]
    have hZ_eq : ‖Zᵀ * A‖ ^ 2 = 5 * c ^ 2 := by linarith
    rw [hW_norm_sq Z] at hZ_eq
    exact mul_right_cancel₀ (pow_ne_zero 2 hc_ne) hZ_eq
  have hcore0_sq :
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 0 k)ᵀ) T) ^ 2 = 729 / 8 := by
    rw [hcore_sq]; simp_rw [hdot_init, Fin.prod_univ_three]; norm_num
  have hcore0 :
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 0 k)ᵀ) T) =
        Real.sqrt (729 / 8) := by
    refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hcore0_sq, Real.sq_sqrt (by norm_num)]
  have hdot_0_ne : ∀ k : Fin 3,
      ∑ i : Fin 2, u i * hooiFactors T r 0 k i ⟨0, by simp [r, n]⟩ ≠ 0 := fun k hk ↦ by
    have h0 := hdot_init k; rw [hk, zero_pow two_ne_zero] at h0; norm_num at h0
  have hdot1_0 : (∑ i : Fin 2, u i * hooiFactors T r 1 0 i ⟨0, by simp [r, n]⟩) ^ 2 = 5 := by
    rw [hooiFactors_succ_apply]
    exact hstep_exact 0 _ fun j hj ↦ by
      have hnot : ¬ j < (0 : Fin 3) := by omega
      simp only [hnot, ↓reduceIte]; exact hdot_0_ne j
  have hdot1_0_ne : ∑ i : Fin 2, u i * hooiFactors T r 1 0 i ⟨0, by simp [r, n]⟩ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hdot1_0; norm_num at hdot1_0
  have hdot1_1 : (∑ i : Fin 2, u i * hooiFactors T r 1 1 i ⟨0, by simp [r, n]⟩) ^ 2 = 5 := by
    rw [hooiFactors_succ_apply]
    exact hstep_exact 1 _ fun j hj ↦ by
      split_ifs with hlt
      · have hj0 : j = 0 := by omega
        subst hj0; exact hdot1_0_ne
      · exact hdot_0_ne j
  have hdot1_1_ne : ∑ i : Fin 2, u i * hooiFactors T r 1 1 i ⟨0, by simp [r, n]⟩ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hdot1_1; norm_num at hdot1_1
  have hdot1_2 : (∑ i : Fin 2, u i * hooiFactors T r 1 2 i ⟨0, by simp [r, n]⟩) ^ 2 = 5 := by
    rw [hooiFactors_succ_apply]
    exact hstep_exact 2 _ fun j hj ↦ by
      have hlt : j < (2 : Fin 3) := by omega
      simp only [hlt, ↓reduceIte]
      fin_cases j
      · exact hdot1_0_ne
      · exact hdot1_1_ne
      · exact absurd rfl hj
  have hcore1_sq :
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 1 k)ᵀ) T) ^ 2 = 125 := by
    rw [hcore_sq, Fin.prod_univ_three, hdot1_0, hdot1_1, hdot1_2]; norm_num
  have hcore1 :
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 1 k)ᵀ) T) = frobeniusNorm T :=
    (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp (hcore1_sq.trans hT_sq.symm)
  have hlt :
      frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 0 k)ᵀ) T) <
        frobeniusNorm (multilinearContract (fun k ↦ (hooiFactors T r 1 k)ᵀ) T) := by
    rw [hcore1, hT_norm, hcore0]
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hT_norm, hcore0, hlt, hcore1⟩

end Witnesses

end Matrix
