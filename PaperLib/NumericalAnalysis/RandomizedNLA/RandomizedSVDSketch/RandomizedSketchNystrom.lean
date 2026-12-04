/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Sqrt

/-!
# PSD Nyström Schur-Complement Error and Oblivious Subspace Embedding Least Squares

This module establishes structural positive-semidefinite (PSD) Nyström approximation results,
Schur-complement residual identities, and oblivious subspace embedding least-squares guarantees
under standard Lean axioms, reusing canonical `Matrix.sketchNystromApprox` and Moore–Penrose
orthogonal range projectors `Y * Y.pinv`.

## Main results

- `PaperLib.NumericalAnalysis.RandomizedNLA.sketchNystromApprox_isSymm`: symmetry preservation
  for `Matrix.sketchNystromApprox S (A * S)` when `A` is symmetric.
- `PaperLib.NumericalAnalysis.RandomizedNLA.sketchNystromApprox_eq_sqrt_mul_rangeProj`:
  square-root orthogonal-projector factorization `A^{1/2} P_{A^{1/2} S} A^{1/2}` for PSD `A`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.sub_sketchNystromApprox_eq_sqrt_mul_one_sub_rangeProj`:
  square-root factorization of the Nyström residual `A - Matrix.sketchNystromApprox S (A * S)`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.nystromPSD_lowRank_schurError`: Loewner sandwich
  `0 ≤ Matrix.sketchNystromApprox S (A * S) ≤ A`, unconditional column interpolation, and exact
  Schur-complement identity whenever `(Sᵀ * A * S).PosDef`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.nystromPSD_blockPartition_schurComplement`:
  equivalence between coordinate-column Nyström elimination and the classical block Schur
  complement.
- `PaperLib.NumericalAnalysis.RandomizedNLA.obliviousSubspaceEmbedding_leastSquares_approx`:
  high-probability `(1 ± ε)` residual preservation and relative-error least-squares guarantee
  for oblivious subspace embeddings.
- `PaperLib.NumericalAnalysis.RandomizedNLA.subspaceEmbedding_leastSquares_approx`:
  deterministic squared-norm subspace embedding least-squares approximation bound.

## References

* A. Gittens and M. W. Mahoney, *Revisiting the Nyström Method for Improved Large-Scale Machine
  Learning* (2013), arXiv:1303.1849, doi:10.48550/arxiv.1303.1849.
* D. Carlson, *What are Schur complements, anyway?* (1986), Linear Algebra and its Applications
  74, 257–275, doi:10.1016/0024-3795(86)90127-8.
* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra* (2014), Foundations and
  Trends in Theoretical Computer Science 10(1–2), 1–157, doi:10.1561/0400000060.
* G. H. Golub and C. F. Van Loan, *Matrix Computations* (4th ed., 2013), Johns Hopkins
  University Press, doi:10.56021/9781421407944.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra* (1997), SIAM,
  doi:10.1137/1.9780898719574.
-/

public section

namespace PaperLib.NumericalAnalysis.RandomizedNLA

open Matrix MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.Frobenius

/-! ### Section 1: Symmetry Preservation for Nyström Low-Rank Approximations -/

section NystromSymm

/-- When `A` is symmetric, `Matrix.sketchNystromApprox S (A * S)` is symmetric. -/
theorem sketchNystromApprox_isSymm {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (S : Matrix (Fin n) (Fin r) ℝ) :
    (Matrix.sketchNystromApprox S (A * S)).IsSymm := by
  have hSAS : (Sᴴ * (A * S)).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_sketchNystromApprox hSAS).eq

end NystromSymm

/-! ### Section 2: PSD Nyström Approximation and Exact Schur-Complement Residual -/

section NystromSchur

private lemma one_sub_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP]
  abel

private lemma rangeProj_isSymm {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (Y * Y.pinv).IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_mul_pinv Y).eq

private lemma rangeProj_mul_self {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (Y * Y.pinv) * (Y * Y.pinv) = Y * Y.pinv := by
  rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

private lemma one_sub_rangeProj_isSymm {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv).IsSymm :=
  Matrix.isSymm_one.sub (rangeProj_isSymm Y)

private lemma one_sub_rangeProj_mul_self {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv) * (1 - Y * Y.pinv) = 1 - Y * Y.pinv :=
  one_sub_idempotent (rangeProj_mul_self Y)

private lemma one_sub_rangeProj_mul_eq_zero {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv) * Y = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

private lemma cfc_sqrt_transpose_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq

private lemma posSemidef_sqrt_mul_proj_mul_sqrt {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) :
    (CFC.sqrt A * P * CFC.sqrt A).PosSemidef := by
  let R := CFC.sqrt A
  have hRs : Rᵀ = R := cfc_sqrt_transpose_real A
  have hfac : R * P * R = (P * R)ᴴ * (P * R) := by
    calc R * P * R = R * (P * P) * R := by rw [hPi]
      _ = (R * Pᵀ) * (P * R) := by rw [hPs.eq]; simp only [Matrix.mul_assoc]
      _ = (P * R)ᴴ * (P * R) := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul P R, hRs]
  change (R * P * R).PosSemidef
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (P * R)

/-- Square-root orthogonal-projector factorization of the PSD Nyström approximation:
for `A.PosSemidef`, `Matrix.sketchNystromApprox S (A * S) =
  CFC.sqrt A * ((CFC.sqrt A * S) * (CFC.sqrt A * S).pinv) * CFC.sqrt A`. -/
theorem sketchNystromApprox_eq_sqrt_mul_rangeProj {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (S : Matrix (Fin n) (Fin r) ℝ) :
    Matrix.sketchNystromApprox S (A * S) =
      CFC.sqrt A * ((CFC.sqrt A * S) * (CFC.sqrt A * S).pinv) * CFC.sqrt A := by
  let R := CFC.sqrt A
  have hRs : Rᵀ = R := cfc_sqrt_transpose_real A
  have hRR : R * R = A := by simpa [R, hRs] using hA.sqrt_mul_transpose_sqrt
  have hSAS : Sᴴ * (A * S) = (R * S)ᴴ * (R * S) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← hRR, Matrix.transpose_mul, hRs]
    simp only [Matrix.mul_assoc]
  have hP : ((R * S) * (R * S).pinv)ᵀ = (R * S) * (R * S).pinv := (rangeProj_isSymm (R * S)).eq
  calc Matrix.sketchNystromApprox S (A * S)
      = (R * (R * S)) * ((R * S)ᴴ * (R * S)).pinv * (R * (R * S))ᵀ := by
          rw [Matrix.sketchNystromApprox_def, hSAS, ← hRR]
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
    _ = R * (((R * S) * (R * S).pinv) * ((R * S) * (R * S).pinv)ᵀ) * R := by
          rw [Matrix.pinv_conjTranspose_mul_self (R * S),
            Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [Matrix.transpose_mul, hRs, Matrix.mul_assoc]
    _ = R * (((R * S) * (R * S).pinv) * ((R * S) * (R * S).pinv)) * R := by rw [hP]
    _ = R * ((R * S) * (R * S).pinv) * R := by rw [rangeProj_mul_self]

/-- Square-root factorization of the Nyström residual:
`A - Matrix.sketchNystromApprox S (A * S) =
  CFC.sqrt A * (1 - (CFC.sqrt A * S) * (CFC.sqrt A * S).pinv) * CFC.sqrt A`. -/
theorem sub_sketchNystromApprox_eq_sqrt_mul_one_sub_rangeProj {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (S : Matrix (Fin n) (Fin r) ℝ) :
    A - Matrix.sketchNystromApprox S (A * S) =
      CFC.sqrt A * (1 - (CFC.sqrt A * S) * (CFC.sqrt A * S).pinv) * CFC.sqrt A := by
  let R := CFC.sqrt A
  have hRs : Rᵀ = R := cfc_sqrt_transpose_real A
  have hRR : R * R = A := by simpa [R, hRs] using hA.sqrt_mul_transpose_sqrt
  rw [sketchNystromApprox_eq_sqrt_mul_rangeProj hA S, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, hRR]

/-- **PSD Nyström approximation and exact Schur-complement residual**: for `A.PosSemidef` and
sketch `S : Matrix (Fin n) (Fin r) ℝ`:
1. `Matrix.sketchNystromApprox S (A * S)` is positive semidefinite;
2. `A - Matrix.sketchNystromApprox S (A * S)` is positive semidefinite;
3. `0 ≤ Matrix.sketchNystromApprox S (A * S)` and `Matrix.sketchNystromApprox S (A * S) ≤ A`
   in the Loewner order;
4. exact column interpolation `(A - Matrix.sketchNystromApprox S (A * S)) * S = 0` holds
   unconditionally;
5. whenever `(Sᵀ * A * S).PosDef`,
   `A - Matrix.sketchNystromApprox S (A * S) = Matrix.schurComplement A (A * S) (Sᵀ * A * S)`. -/
theorem nystromPSD_lowRank_schurError {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (S : Matrix (Fin n) (Fin r) ℝ) :
    (Matrix.sketchNystromApprox S (A * S)).PosSemidef ∧
    (A - Matrix.sketchNystromApprox S (A * S)).PosSemidef ∧
    (0 ≤ Matrix.sketchNystromApprox S (A * S) ∧ Matrix.sketchNystromApprox S (A * S) ≤ A) ∧
    (A - Matrix.sketchNystromApprox S (A * S)) * S = 0 ∧
    ((Sᵀ * A * S).PosDef →
      A - Matrix.sketchNystromApprox S (A * S) =
        Matrix.schurComplement A (A * S) (Sᵀ * A * S)) := by
  have hN_psd : (Matrix.sketchNystromApprox S (A * S)).PosSemidef := by
    rw [sketchNystromApprox_eq_sqrt_mul_rangeProj hA S]
    exact posSemidef_sqrt_mul_proj_mul_sqrt (rangeProj_isSymm _) (rangeProj_mul_self _)
  have hres_psd : (A - Matrix.sketchNystromApprox S (A * S)).PosSemidef := by
    rw [sub_sketchNystromApprox_eq_sqrt_mul_one_sub_rangeProj hA S]
    exact posSemidef_sqrt_mul_proj_mul_sqrt
      (one_sub_rangeProj_isSymm _) (one_sub_rangeProj_mul_self _)
  have hloew : 0 ≤ Matrix.sketchNystromApprox S (A * S) ∧
      Matrix.sketchNystromApprox S (A * S) ≤ A :=
    ⟨Matrix.le_iff.mpr (by simpa using hN_psd), Matrix.le_iff.mpr hres_psd⟩
  have hinterp : (A - Matrix.sketchNystromApprox S (A * S)) * S = 0 := by
    rw [sub_sketchNystromApprox_eq_sqrt_mul_one_sub_rangeProj hA S, Matrix.mul_assoc,
      Matrix.mul_assoc (CFC.sqrt A), one_sub_rangeProj_mul_eq_zero, Matrix.mul_zero]
  refine ⟨hN_psd, hres_psd, hloew, hinterp, fun hSAS ↦ ?_⟩
  rw [Matrix.sketchNystromApprox_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc Sᵀ A S,
    hSAS.isUnit.pinv_eq_inv,
    Matrix.schurComplement_eq_sub_transpose A (A * S) (Sᵀ * A * S)]

/-- **Block-partition Nyström elimination equals the classical Schur complement**: for a block
symmetric matrix `A` formed from `A₁₁`, `A₁₂`, `A₁₂ᵀ`, `A₂₂` with `A₁₁.PosDef` and first-block
coordinate selector `E₁`, `A - Matrix.sketchNystromApprox E₁ (A * E₁)` vanishes outside the
bottom-right block, where it equals `Matrix.schurComplement A₂₂ A₁₂ᵀ A₁₁` (and is PSD whenever
`A` is PSD). -/
theorem nystromPSD_blockPartition_schurComplement {k m : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin m) ℝ)
    (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (hA₁₁ : A₁₁.PosDef) :
    let A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
      (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂).reindex finSumFinEquiv finSumFinEquiv
    let E₁ : Matrix (Fin (k + m)) (Fin k) ℝ :=
      Matrix.of fun i j ↦ if i = Fin.castAdd m j then 1 else 0
    (A - Matrix.sketchNystromApprox E₁ (A * E₁)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks 0 0 0 (Matrix.schurComplement A₂₂ A₁₂ᵀ A₁₁) ∧
    (A.PosSemidef → (Matrix.schurComplement A₂₂ A₁₂ᵀ A₁₁).PosSemidef) := by
  intro A E₁
  have hE1_inl (a j : Fin k) : E₁ (Fin.castAdd m a) j = if a = j then 1 else 0 := by
    simp [E₁, Fin.ext_iff]
  have hE1_inr (a : Fin m) (j : Fin k) : E₁ (Fin.natAdd k a) j = 0 := by
    simp only [E₁, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hA_blk : A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ := by
    ext x y; simp [A]
  have hA11 (i j : Fin k) : A (Fin.castAdd m i) (Fin.castAdd m j) = A₁₁ i j := by
    simpa [finSumFinEquiv] using congrFun (congrFun hA_blk (Sum.inl i)) (Sum.inl j)
  have hA12 (i : Fin k) (j : Fin m) : A (Fin.castAdd m i) (Fin.natAdd k j) = A₁₂ i j := by
    simpa [finSumFinEquiv] using congrFun (congrFun hA_blk (Sum.inl i)) (Sum.inr j)
  have hA21 (i : Fin m) (j : Fin k) : A (Fin.natAdd k i) (Fin.castAdd m j) = A₁₂ᵀ i j := by
    simpa [finSumFinEquiv] using congrFun (congrFun hA_blk (Sum.inr i)) (Sum.inl j)
  have hA22 (i j : Fin m) : A (Fin.natAdd k i) (Fin.natAdd k j) = A₂₂ i j := by
    simpa [finSumFinEquiv] using congrFun (congrFun hA_blk (Sum.inr i)) (Sum.inr j)
  have hAE₁_inl (i j : Fin k) : (A * E₁) (Fin.castAdd m i) j = A₁₁ i j := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [finSumFinEquiv, hA11, hA12, hE1_inl, hE1_inr]
  have hAE₁_inr (i : Fin m) (j : Fin k) : (A * E₁) (Fin.natAdd k i) j = A₁₂ᵀ i j := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [finSumFinEquiv, hA21, hA22, hE1_inl, hE1_inr]
  have hSAS : E₁ᵀ * A * E₁ = A₁₁ := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [finSumFinEquiv, hE1_inl, hE1_inr, hAE₁_inl]
  have hunit : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₁₁.isUnit
  have hA₁₁_mul_inv : A₁₁ * A₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁₁ hunit
  have hA₁₁_inv_mul : A₁₁⁻¹ * A₁₁ = 1 := Matrix.nonsing_inv_mul A₁₁ hunit
  have hSym : A₁₁ᵀ = A₁₁ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA₁₁.isHermitian.eq
  have hN_pinv : (E₁ᵀ * (A * E₁)).pinv = A₁₁⁻¹ := by
    rw [← Matrix.mul_assoc E₁ᵀ A E₁, hSAS, hA₁₁.isUnit.pinv_eq_inv]
  have hAE_inv_inl (i a : Fin k) :
      ((A * E₁) * A₁₁⁻¹) (Fin.castAdd m i) a = (A₁₁ * A₁₁⁻¹) i a := by
    simp only [Matrix.mul_apply, hAE₁_inl]
  have hAE_inv_inr (i : Fin m) (a : Fin k) :
      ((A * E₁) * A₁₁⁻¹) (Fin.natAdd k i) a = (A₁₂ᵀ * A₁₁⁻¹) i a := by
    simp only [Matrix.mul_apply, hAE₁_inr]
  refine ⟨?_, fun hA_psd ↦ ?_⟩
  · ext x y
    rcases x with i₁ | i₂ <;> rcases y with j₁ | j₂
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sketchNystromApprox_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, hN_pinv, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply, sub_eq_zero, finSumFinEquiv_apply_left]
      rw [hA11, Matrix.mul_apply]
      simp only [hAE_inv_inl, Matrix.transpose_apply, hAE₁_inl]
      change A₁₁ i₁ j₁ = ((A₁₁ * A₁₁⁻¹) * A₁₁ᵀ) i₁ j₁
      rw [hA₁₁_mul_inv, Matrix.one_mul, hSym]
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sketchNystromApprox_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, hN_pinv, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, sub_eq_zero, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [hA12, Matrix.mul_apply]
      simp only [hAE_inv_inl, Matrix.transpose_apply, hAE₁_inr]
      change A₁₂ i₁ j₂ = ((A₁₁ * A₁₁⁻¹) * A₁₂) i₁ j₂
      rw [hA₁₁_mul_inv, Matrix.one_mul]
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sketchNystromApprox_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, hN_pinv, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, sub_eq_zero, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [hA21, Matrix.mul_apply]
      simp only [hAE_inv_inr, Matrix.transpose_apply, hAE₁_inl]
      change A₁₂ᵀ i₂ j₁ = (A₁₂ᵀ * A₁₁⁻¹ * A₁₁ᵀ) i₂ j₁
      rw [hSym, Matrix.mul_assoc, hA₁₁_inv_mul, Matrix.mul_one]
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sketchNystromApprox_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, hN_pinv, Matrix.fromBlocks_apply₂₂,
        Matrix.schurComplement_eq_sub_transpose, finSumFinEquiv_apply_right]
      rw [hA22, Matrix.mul_apply]
      simp only [hAE_inv_inr, Matrix.transpose_apply, hAE₁_inr]
      rfl
  · have hblk_psd : (Matrix.fromBlocks A₂₂ A₁₂ᵀ (A₁₂ᵀ)ᴴ A₁₁).PosSemidef := by
      have hsub := hA_psd.submatrix (fun x : Fin m ⊕ Fin k ↦ finSumFinEquiv (Sum.swap x))
      convert hsub using 1
      ext (i | i) (j | j) <;> simp [A, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_schurComplement_of_fromBlocks hblk_psd hA₁₁

end NystromSchur

/-! ### Section 3: Oblivious Subspace Embedding Least-Squares Approximation -/

section ObliviousLeastSquares

private lemma toEuclideanLin_sub_mem_range_sup_span {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin x - b ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b} :=
  Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b)))

private lemma toEuclideanLin_mul_sub {m n d : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    S.toEuclideanLin (A.toEuclideanLin x - b) = (S * A).toEuclideanLin x - S.toEuclideanLin b := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]

private lemma isNormSubspaceEmbedding_leastSquares_pair {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hS : S.IsNormSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      (1 - ε) * ‖A.toEuclideanLin x - b‖ ≤ ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ∧
      ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ≤ (1 + ε) * ‖A.toEuclideanLin x - b‖) ∧
    (∀ xTilde : EuclideanSpace ℝ (Fin d),
      (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde →
        ∀ x : EuclideanSpace ℝ (Fin d),
          ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ ∧
          (ε ≤ 1 / 2 → ‖A.toEuclideanLin xTilde - b‖ ≤
            (1 + 4 * ε) * ‖A.toEuclideanLin x - b‖)) := by
  have hpair (x : EuclideanSpace ℝ (Fin d)) :
      (1 - ε) * ‖A.toEuclideanLin x - b‖ ≤ ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ∧
      ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ≤ (1 + ε) * ‖A.toEuclideanLin x - b‖ := by
    rw [← toEuclideanLin_mul_sub S A b x]
    exact ⟨hS.le_norm (toEuclideanLin_sub_mem_range_sup_span A b x),
      hS.norm_le (toEuclideanLin_sub_mem_range_sup_span A b x)⟩
  refine ⟨hpair, fun xTilde hxTilde x ↦ ?_⟩
  have h1ε : 0 < 1 - ε := hS.one_sub_pos
  have hmain : ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ε, mul_comm _ (1 - ε)]
    exact (hpair xTilde).1.trans ((hxTilde x).trans (hpair x).2)
  refine ⟨hmain, fun hhalf ↦ hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [div_le_iff₀ h1ε]
  nlinarith [hS.nonneg, hhalf]

/-- **Oblivious Subspace Embedding `(1 ± ε)` Least-Squares Approximation**:
if `μ` is an `(r, ε, δ)`-oblivious subspace embedding on `Matrix (Fin m) (Fin n) ℝ` with
`d + 1 ≤ r` and `r ≤ n`, then with `μ`-probability at least `1 - δ`, the sketch `S` preserves all
residuals within `(1 ± ε)` and every sketched least-squares solution `xTilde` achieves
`‖A xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A x - b‖` (and `≤ (1 + 4 * ε) * ‖A x - b‖` when
`ε ≤ 1 / 2`). -/
theorem obliviousSubspaceEmbedding_leastSquares_approx {m n d r : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ) (hdr : d + 1 ≤ r) (hrn : r ≤ n)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    1 - δ ≤ μ.real {S : Matrix (Fin m) (Fin n) ℝ |
      (∀ x : EuclideanSpace ℝ (Fin d),
        (1 - ε) * ‖A.toEuclideanLin x - b‖ ≤ ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ∧
        ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ≤ (1 + ε) * ‖A.toEuclideanLin x - b‖) ∧
      (∀ xTilde : EuclideanSpace ℝ (Fin d),
        (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde →
          ∀ x : EuclideanSpace ℝ (Fin d),
            ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ ∧
            (ε ≤ 1 / 2 → ‖A.toEuclideanLin xTilde - b‖ ≤
              (1 + 4 * ε) * ‖A.toEuclideanLin x - b‖))} := by
  let V := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}
  have hV_dim : Module.finrank ℝ V ≤ d + 1 := by
    change Module.finrank ℝ ↥(LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ≤ d + 1
    have hfinrank_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.toEuclideanLin) (Submodule.span ℝ {b})
    have hfinrank_range : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ d := by
      simpa using LinearMap.finrank_range_le A.toEuclideanLin
    have hfinrank_span : Module.finrank ℝ (Submodule.span ℝ {b}) ≤ 1 :=
      (finrank_span_le_card ({b} : Set (EuclideanSpace ℝ (Fin n)))).trans (by simp)
    omega
  have hμ_V := (hμ.mono_rank (hV_dim.trans hdr) hrn).prob_subspace_ge (W := V) rfl
  have hμ_prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact hμ_V.trans (measureReal_mono fun _ hS ↦ isNormSubspaceEmbedding_leastSquares_pair hS)

/-- **Deterministic `(1 ± ε)` Subspace Embedding Least-Squares Approximation**:
if `S` is a squared-norm `ε`-subspace embedding (`0 ≤ ε < 1`) for
`LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}` and `xTilde` is a sketched least-squares
solution to `(S * A) x ≈ S b`, then `‖A xTilde - b‖ ≤ √((1 + ε) / (1 - ε)) * ‖A x - b‖`
for all `x`, and if `ε ≤ 1 / 2`, `‖A xTilde - b‖ ≤ (1 + 2 * ε) * ‖A x - b‖`. -/
theorem subspaceEmbedding_leastSquares_approx {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε)
    {xTilde : EuclideanSpace ℝ (Fin d)}
    (hxTilde : (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin xTilde - b‖ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ ∧
    (ε ≤ 1 / 2 → ‖A.toEuclideanLin xTilde - b‖ ≤ (1 + 2 * ε) * ‖A.toEuclideanLin x - b‖) := by
  have h1ε : 0 < 1 - ε := hS.one_sub_pos
  have h1εp : 0 < 1 + ε := by linarith [hS.nonneg]
  have hopt_sq : ‖(S * A).toEuclideanLin xTilde - S.toEuclideanLin b‖ ^ 2 ≤
      ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hxTilde x)
  have hlo := hS.le_norm_sq (toEuclideanLin_sub_mem_range_sup_span A b xTilde)
  have hhi := hS.norm_sq_le (toEuclideanLin_sub_mem_range_sup_span A b x)
  rw [toEuclideanLin_mul_sub] at hlo hhi
  have hsq : ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
      ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ε, mul_comm _ (1 - ε)]
    linarith
  have hsqrt : ‖A.toEuclideanLin xTilde - b‖ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg h1εp.le h1ε.le)]
    exact hsq
  refine ⟨hsqrt, fun hhalf ↦ hsqrt.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  refine Real.sqrt_le_iff.mpr ⟨by linarith [hS.nonneg], ?_⟩
  rw [div_le_iff₀ h1ε]
  nlinarith [hS.nonneg, hhalf, sq_nonneg ε]

end ObliviousLeastSquares

/-! ### Section 4: Internal Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Internal positive non-vacuity check exercising a coupled non-diagonal `Fin 2 × Fin 2` matrix,
PSD Nyström Schur complement (`0 < Matrix.sketchNystromApprox S (A * S) < A` and exact
`Matrix.schurComplement`), and `(1 ± ε)` sketched least-squares approximation. -/
private theorem exists_hmt_nystrom_ose_positive_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 1) ℝ)
      (A_ls : Matrix (Fin 2) (Fin 1) ℝ) (S_ls : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (xTilde : EuclideanSpace ℝ (Fin 1)),
      ¬ A.IsDiag ∧ A.PosSemidef ∧ (Sᵀ * A * S).PosDef ∧
      0 < Matrix.sketchNystromApprox S (A * S) ∧ Matrix.sketchNystromApprox S (A * S) < A ∧
      A - Matrix.sketchNystromApprox S (A * S) =
        Matrix.schurComplement A (A * S) (Sᵀ * A * S) ∧
      S_ls.IsSubspaceEmbedding (LinearMap.range A_ls.toEuclideanLin ⊔ Submodule.span ℝ {b})
        (1 / 2) ∧
      (S_ls * A_ls).IsLeastSquaresSol (S_ls.toEuclideanLin b) xTilde ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        ‖A_ls.toEuclideanLin xTilde - b‖ ≤ 2 * ‖A_ls.toEuclideanLin x - b‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hA_nondiag : ¬ A.IsDiag := fun h ↦ by have h01 : A 0 1 = 0 := h (by decide); simp [A] at h01
  have hA_psd : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun x ↦ by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hSAS_eq : Sᵀ * A * S = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSAS_pd : (Sᵀ * A * S).PosDef := by
    rw [hSAS_eq]
    exact Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; simp)
      fun x hx ↦ by
        have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val_zero, star_trivial]
        nlinarith [sq_pos_iff.mpr hx0]
  have hpinv2 : (!![(2 : ℝ)]).pinv = !![2⁻¹] :=
    (Matrix.IsUnit.pinv_eq_inv (by simp [Matrix.isUnit_iff_isUnit_det])).trans
      (Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp))
  obtain ⟨_, _, ⟨hN0, hNA⟩, _, hschur⟩ := nystromPSD_lowRank_schurError hA_psd S
  have hN_ne0 : Matrix.sketchNystromApprox S (A * S) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [Matrix.sketchNystromApprox_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc Sᵀ A S, hSAS_eq,
      hpinv2] at h00
    simp [A, S, Matrix.mul_apply] at h00
  have hN_neA : Matrix.sketchNystromApprox S (A * S) ≠ A := fun hEq ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
    rw [Matrix.sketchNystromApprox_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc Sᵀ A S, hSAS_eq,
      hpinv2] at h11
    simp [A, S, Matrix.mul_apply] at h11
    norm_num at h11
  let A_ls : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let S_ls : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 4 / 5]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xTilde : EuclideanSpace ℝ (Fin 1) := (S_ls * A_ls).pinv.toEuclideanLin (S_ls.toEuclideanLin b)
  have hS_ls : S_ls.IsSubspaceEmbedding
      (LinearMap.range A_ls.toEuclideanLin ⊔ Submodule.span ℝ {b}) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun y _ ↦ ?_⟩
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (S_ls.toEuclideanLin y) 0 = y 0 := by
      simp [S_ls, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have h1 : (S_ls.toEuclideanLin y) 1 = 4 / 5 * y 1 := by
      simp [S_ls, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hx_sol := Matrix.isLeastSquaresSol_pinv (S_ls * A_ls) (S_ls.toEuclideanLin b)
  refine ⟨A, S, A_ls, S_ls, b, xTilde, hA_nondiag, hA_psd, hSAS_pd,
    lt_of_le_of_ne hN0 hN_ne0.symm, lt_of_le_of_ne hNA hN_neA, hschur hSAS_pd, hS_ls, hx_sol,
    fun x ↦ ?_⟩
  simpa only [show (1 + 2 * (1 / 2) : ℝ) = 2 by norm_num] using
    (subspaceEmbedding_leastSquares_approx hS_ls hx_sol x).2 (by norm_num)

/-- Internal negative sharpness check showing necessity of full row rank, PSD positivity, and
subspace-embedding preservation. -/
private theorem exists_hmt_nystrom_ose_negative_witness :
    (∃ (A Ω : Matrix (Fin 2) (Fin 2) ℝ) (S₂ : Matrix (Fin 2) (Fin 1) ℝ)
       (V₂ : Matrix (Fin 2) (Fin 1) ℝ) (V₁ : Matrix (Fin 2) (Fin 1) ℝ),
      V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 ∧ S₂ = A * V₂ ∧
      ¬ (‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2 ≤
          ‖S₂‖ ^ 2 + ‖S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2)) ∧
    (∃ (A_ind : Matrix (Fin 2) (Fin 2) ℝ) (S_ind : Matrix (Fin 2) (Fin 1) ℝ),
      A_ind.IsSymm ∧ ¬ (A_ind - Matrix.sketchNystromApprox S_ind (A_ind * S_ind)).PosSemidef) ∧
    (∃ (A_ls : Matrix (Fin 2) (Fin 1) ℝ) (S_bad : Matrix (Fin 2) (Fin 2) ℝ)
       (b : EuclideanSpace ℝ (Fin 2)) (xTilde : EuclideanSpace ℝ (Fin 1)),
      (S_bad * A_ls).IsLeastSquaresSol (S_bad.toEuclideanLin b) xTilde ∧
      ∀ C : ℝ, ¬ ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖A_ls.toEuclideanLin xTilde - b‖ ≤ C * ‖A_ls.toEuclideanLin x - b‖) := by
  refine ⟨?_, ?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let S₂ : Matrix (Fin 2) (Fin 1) ℝ := A * V₂
    refine ⟨A, 0, S₂, V₂, V₁, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j; simp [V₂, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j; simp [V₁, V₂, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [V₁, V₂]
    · simp only [Matrix.mul_zero, Matrix.pinv_zero, sub_zero, Matrix.one_mul,
        norm_zero, sq, zero_mul, add_zero]
      have hLHS : ‖A‖ ^ 2 = 5 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        norm_num [A, Fin.sum_univ_two]
      have hRHS : ‖S₂‖ ^ 2 = 1 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        norm_num [S₂, A, V₂, Matrix.mul_apply, Fin.sum_univ_two]
      linarith
  · let A_ind : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]
    let S_ind : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    refine ⟨A_ind, S_ind, by ext i j; fin_cases i <;> fin_cases j <;> simp [A_ind], fun hpsd ↦ ?_⟩
    have hSAS : S_indᵀ * A_ind * S_ind = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [A_ind, S_ind, Matrix.mul_apply, Fin.sum_univ_two]
    have hquad := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    have h00 : (A_ind - Matrix.sketchNystromApprox S_ind (A_ind * S_ind)) 0 0 = -1 := by
      rw [Matrix.sub_apply, Matrix.sketchNystromApprox_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.mul_assoc S_indᵀ A_ind S_ind, hSAS, Matrix.pinv_one, Matrix.mul_one]
      simp [A_ind, S_ind, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial, mul_one, mul_zero, add_zero] at hquad
    linarith
  · let A_ls : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let S_bad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hSA : S_bad * A_ls = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A_ls, S_bad, Matrix.mul_apply, Fin.sum_univ_two]
    have hSb : S_bad.toEuclideanLin b = 0 := by
      ext i; fin_cases i <;>
        simp [S_bad, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    refine ⟨A_ls, S_bad, b, 0, ?_, fun C hC ↦ ?_⟩
    · rw [hSA, hSb]; exact Matrix.isLeastSquaresSol_zero_left 0 0
    · have hbd := hC (WithLp.toLp 2 ![1])
      have hlhs : ‖A_ls.toEuclideanLin 0 - b‖ = 1 := by
        rw [map_zero, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg b),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [b]
      have hrhs : A_ls.toEuclideanLin (WithLp.toLp 2 ![1]) - b = 0 := by
        ext i; fin_cases i <;> simp [A_ls, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hlhs, hrhs, norm_zero, mul_zero] at hbd
      norm_num at hbd

end Witnesses

end PaperLib.NumericalAnalysis.RandomizedNLA
